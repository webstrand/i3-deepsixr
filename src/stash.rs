//! Stashing whole workspaces into the scratchpad, driven from rofi.
//!
//! `deepsixr stash` and `deepsixr unstash` are rofi script modes (see
//! rofi-script(5)), meant to be shown as two tabs of one rofi. All state lives
//! in i3's tree, so the modes run as their own processes, independent of the
//! daemon.

use crate::{
	Direction, WorkspaceSwitchError, find_in_tree, number_right_of_focused, quote, split_number,
	workspace_switch,
};
use i3_ipc::{reply, I3Stream};
use std::io;

/// Prefix of the mark that records a stash on its container. The rest of the
/// mark is a JSON array of the stash name and the name of the workspace it was
/// stashed from. Keeping this in i3's tree rather than in deepsixr lets stashes
/// outlive a restart of deepsixr (or an in-place restart of i3). The leading
/// underscore keeps i3 from drawing the mark in title bars.
const STASH_MARK: &str = "_deepsixr-stash:";

/// A stashed workspace, as recorded by its mark.
pub struct Stash {
	pub con_id: usize,
	mark: String,
	name: String,
	workspace: String,
}

impl Stash {
	/// What rofi shows for the stash: the label of its name, or the whole name
	/// if it is only a number, as stashes made before labels were could be.
	fn shown(&self) -> &str {
		match label(&self.name) {
			"" => &self.name,
			label => label,
		}
	}
}

pub fn stashes(tree: &reply::Node) -> Vec<Stash> {
	let mut stashes = Vec::new();
	collect_stashes(tree, &mut stashes);
	stashes
}

fn collect_stashes(node: &reply::Node, stashes: &mut Vec<Stash>) {
	if let Some(reply::Marks(marks)) = &node.marks {
		for mark in marks {
			let Some(json) = mark.strip_prefix(STASH_MARK) else {
				continue;
			};
			match serde_json::from_str::<(String, String)>(json) {
				Ok((name, workspace)) => stashes.push(Stash {
					con_id: node.id,
					mark: mark.clone(),
					name,
					workspace,
				}),
				Err(e) => eprintln!("Unreadable stash mark {:?}: {}", mark, e),
			}
		}
	}
	for child in node.nodes.iter().chain(&node.floating_nodes) {
		collect_stashes(child, stashes);
	}
}

#[derive(thiserror::Error, Debug)]
pub enum StashError {
	#[error("Failed to command i3: {0}")]
	I3Error(#[from] io::Error),
	#[error("no focused workspace was found")]
	NoFocusedWorkspace,
	#[error("focused workspace was not found in tree")]
	FocusedWorkspaceNotInTree,
	#[error("focused workspace did not have a Con child")]
	WorkspaceMissingCon,
	#[error("no stash is named {0:?}")]
	NoSuchStash(String),
}

/// One step of the stash tab. Without a selection, it offers the label of the
/// focused workspace's name, if it has one. A selection, offered or typed,
/// stashes the focused workspace under its label unless that is empty or a
/// stash is already shown under it.
pub fn rofi_stash(selection: Option<&str>) -> Result<(), StashError> {
	let mut i3 = I3Stream::conn_sub(&[])?;
	let stashes = stashes(&i3.get_tree()?);
	let message = match selection.map(label) {
		Some("") => Some("a stash needs a name, not only a number".to_string()),
		Some(name) if stashes.iter().any(|s| s.shown() == name) => {
			Some(format!("a stash is already named {}", escape_markup(name)))
		}
		Some(name) => return stash(&mut i3, name),
		None => None,
	};
	let focused = focused_workspace(&mut i3)?;
	println!("\0prompt\x1fstash as");
	if let Some(message) = message {
		println!("\0message\x1f{message}");
	}
	match label(&focused.name) {
		"" => {}
		name => println!("{name}"),
	}
	Ok(())
}

/// rofi's ROFI_RETV for kb-custom-1 (Alt+1 by default), which the listing
/// enables with use-hot-keys.
const RETV_CUSTOM_1: u32 = 10;

/// One step of the unstash tab. Without a selection, it lists the stashes.
/// Selecting one unstashes it under the label of its name, or of the
/// workspace it was stashed from if the name has none. Selecting one with
/// kb-custom-1 instead asks for the label, offering both; anything may also
/// be typed. See `unstash` for where the workspace goes. rofi's ROFI_DATA
/// tells the steps apart: rofi keeps it for the tab, so the listing sets it
/// too, rather than leaving a stash name from an abandoned step.
pub fn rofi_unstash(selection: Option<&str>) -> Result<(), StashError> {
	let mut i3 = I3Stream::conn_sub(&[])?;
	let data = std::env::var("ROFI_DATA").unwrap_or_default();
	let retv = std::env::var("ROFI_RETV")
		.ok()
		.and_then(|r| r.parse::<u32>().ok());
	let stashes = stashes(&i3.get_tree()?);
	// Rows carry the full stash name as their info. Typed text has none, and
	// is looked up by what the rows show.
	let info = std::env::var("ROFI_INFO").ok();
	let selected = |name: &str| match &info {
		Some(info) => stashes.iter().find(|s| s.name == *info),
		None => stashes.iter().find(|s| s.shown() == name),
	};
	match (selection, data.strip_prefix("as:")) {
		(Some(workspace_name), Some(stash_name)) => unstash(&mut i3, stash_name, workspace_name)?,
		(Some(name), None)
			if let Some(stash) = selected(name)
				&& retv != Some(RETV_CUSTOM_1) =>
		{
			let chosen = match label(&stash.name) {
				"" => &stash.workspace,
				_ => &stash.name,
			};
			unstash(&mut i3, &stash.name, chosen)?
		}
		(Some(name), None) if let Some(stash) = selected(name) => {
			println!("\0prompt\x1funstash as");
			println!("\0data\x1fas:{}", stash.name);
			let (from, name) = (label(&stash.workspace), label(&stash.name));
			if !from.is_empty() {
				println!("{from}");
			}
			if !name.is_empty() && name != from {
				println!("{name}");
			}
		}
		(selection, _) => {
			println!("\0prompt\x1funstash");
			println!("\0data\x1flist");
			println!("\0use-hot-keys\x1ftrue");
			if let Some(name) = selection {
				println!("\0message\x1fno stash is named {}", escape_markup(name));
			}
			for stash in &stashes {
				println!("{}\0info\x1f{}", stash.shown(), stash.name);
			}
		}
	}
	Ok(())
}

/// rofi renders the message as Pango markup.
fn escape_markup(s: &str) -> String {
	s.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;")
}

fn focused_workspace(i3: &mut I3Stream) -> Result<reply::Workspace, StashError> {
	i3.get_workspaces()?
		.into_iter()
		.find(|w| w.focused)
		.ok_or(StashError::NoFocusedWorkspace)
}

/// Move the focused workspace's tiled contents, layout included, into the
/// scratchpad as one container. `split toggle` on a workspace with several
/// children makes i3 wrap them all in a new container; with one child, that
/// child is moved as is.
fn stash(i3: &mut I3Stream, stash_name: &str) -> Result<(), StashError> {
	let workspace = focused_workspace(i3)?;
	i3.run_command(format!("[con_id={}] split toggle", workspace.id))?;
	let root = i3.get_tree()?;

	let &reply::Node { id: con_id, .. } = find_in_tree(&root, workspace.id)
		.ok_or(StashError::FocusedWorkspaceNotInTree)?
		.nodes
		.get(0)
		.ok_or(StashError::WorkspaceMissingCon)?;

	let mark = format!(
		"{STASH_MARK}{}",
		serde_json::to_string(&(stash_name, &workspace.name)).expect("strings serialize")
	);
	i3.run_command(format!(
		"[con_id={con_id}] mark --add {}; [con_id={con_id}] move scratchpad",
		quote(&mark)
	))?;

	if let Err(WorkspaceSwitchError::NotFound) = workspace_switch(i3, Direction::Left) {
		let _ = workspace_switch(i3, Direction::Right);
	}
	Ok(())
}

/// The part of a workspace name after its number and the colon that usually
/// follows, e.g. "spotify" for "4:spotify". An unnumbered name is returned
/// whole.
fn label(name: &str) -> &str {
	match split_number(name) {
		Some((_, rest)) => rest.strip_prefix(':').unwrap_or(rest),
		None => name,
	}
}

/// Unstash into a new workspace directly right of the focused one on its
/// output, named by a number and the label of the chosen name. Any number in
/// the chosen name is dropped.
fn unstash(i3: &mut I3Stream, stash_name: &str, chosen_name: &str) -> Result<(), StashError> {
	let stash = stashes(&i3.get_tree()?)
		.into_iter()
		.find(|s| s.name == stash_name)
		.ok_or_else(|| StashError::NoSuchStash(stash_name.to_string()))?;
	let num = number_right_of_focused(i3)?;
	let workspace_name = match label(chosen_name) {
		"" => num.to_string(),
		label => format!("{num}:{label}"),
	};
	let workspace_name = workspace_name.as_str();
	let con_id = stash.con_id;
	i3.run_command(format!(
		"[con_id={con_id}] move to workspace {}; [con_id={con_id}] floating disable; unmark {}",
		quote(workspace_name),
		quote(&stash.mark),
	))?;
	i3.run_command(format!("workspace {}", quote(workspace_name)))?;
	Ok(())
}
