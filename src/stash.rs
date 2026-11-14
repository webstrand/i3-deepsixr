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
/// mark is a JSON array of the stash name and the label of the workspace it
/// was stashed from; workspace numbers are not kept, since unstashing picks a
/// new one. Keeping this in i3's tree rather than in deepsixr lets stashes
/// outlive a restart of deepsixr (or an in-place restart of i3). The leading
/// underscore keeps i3 from drawing the mark in title bars.
const STASH_MARK: &str = "_deepsixr-stash:";

/// A stashed workspace, as recorded by its mark.
pub struct Stash {
	pub con_id: usize,
	mark: String,
	/// A label, never empty.
	name: String,
	/// The label of the workspace it was stashed from, which may be empty.
	from: String,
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
				Ok((name, from)) => stashes.push(Stash {
					con_id: node.id,
					mark: mark.clone(),
					name,
					from,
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
	#[error("no workspace is named {0:?}")]
	NoSuchWorkspace(String),
	#[error("workspace {0:?} was not found in tree")]
	WorkspaceNotInTree(String),
	#[error("workspace {0:?} did not have a Con child")]
	WorkspaceMissingCon(String),
	#[error("a stash needs a name, not only a number: {0:?}")]
	EmptyName(String),
	#[error("a stash is already named {0:?}")]
	NameTaken(String),
	#[error("no stash is named {0:?}")]
	NoSuchStash(String),
	#[error("failed to encode the stash mark: {0}")]
	EncodeMark(#[source] serde_json::Error),
}

/// One step of the stash tab. Without a selection, it offers the label of the
/// focused workspace's name, if it has one. A selection, offered or typed,
/// stashes the focused workspace under its label unless that is empty or a
/// stash already has it.
pub fn rofi_stash(selection: Option<&str>) -> Result<(), StashError> {
	let mut i3 = I3Stream::conn_sub(&[])?;
	let stashes = stashes(&i3.get_tree()?);
	let message = match selection.map(label) {
		Some("") => Some("a stash needs a name, not only a number".to_string()),
		Some(name) if stashes.iter().any(|s| s.name == name) => {
			Some(format!("a stash is already named {}", escape_markup(name)))
		}
		Some(name) => {
			let focused = focused_workspace(&mut i3)?;
			return stash(&mut i3, &focused.name, name);
		}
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
/// Selecting one unstashes it under its name. Selecting one with kb-custom-1
/// instead asks for the label, offering the name and the label of the
/// workspace it was stashed from; anything may also be typed. See `unstash` for where the workspace goes. rofi's ROFI_DATA
/// tells the steps apart: rofi keeps it for the tab, so the listing sets it
/// too, rather than leaving a stash name from an abandoned step.
pub fn rofi_unstash(selection: Option<&str>) -> Result<(), StashError> {
	let mut i3 = I3Stream::conn_sub(&[])?;
	let data = std::env::var("ROFI_DATA").unwrap_or_default();
	let retv = std::env::var("ROFI_RETV")
		.ok()
		.and_then(|r| r.parse::<u32>().ok());
	let stashes = stashes(&i3.get_tree()?);
	let selected = |name: &str| stashes.iter().find(|s| s.name == name);
	match (selection, data.strip_prefix("as:")) {
		(Some(workspace_name), Some(stash_name)) => unstash(&mut i3, stash_name, workspace_name)?,
		(Some(name), None)
			if let Some(stash) = selected(name)
				&& retv != Some(RETV_CUSTOM_1) =>
		{
			unstash(&mut i3, &stash.name, &stash.name)?
		}
		(Some(name), None) if let Some(stash) = selected(name) => {
			println!("\0prompt\x1funstash as");
			println!("\0data\x1fas:{}", stash.name);
			println!("{}", stash.name);
			if !stash.from.is_empty() && stash.from != stash.name {
				println!("{}", stash.from);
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
				println!("{}", stash.name);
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

/// Move a workspace's tiled contents, layout included, into the scratchpad as
/// one container, stashed under the label of `stash_name`. `split toggle` on a
/// workspace with several children makes i3 wrap them all in a new container;
/// with one child, that child is moved as is. If the workspace had focus,
/// focus moves to its neighbor.
pub fn stash(i3: &mut I3Stream, workspace_name: &str, stash_name: &str) -> Result<(), StashError> {
	let stash_name = match label(stash_name) {
		"" => return Err(StashError::EmptyName(stash_name.to_string())),
		label => label,
	};
	if stashes(&i3.get_tree()?)
		.iter()
		.any(|s| s.name == stash_name)
	{
		return Err(StashError::NameTaken(stash_name.to_string()));
	}
	let workspace = i3
		.get_workspaces()?
		.into_iter()
		.find(|w| w.name == workspace_name)
		.ok_or_else(|| StashError::NoSuchWorkspace(workspace_name.to_string()))?;
	i3.run_command(format!("[con_id={}] split toggle", workspace.id))?;
	let root = i3.get_tree()?;

	let &reply::Node { id: con_id, .. } = find_in_tree(&root, workspace.id)
		.ok_or_else(|| StashError::WorkspaceNotInTree(workspace.name.clone()))?
		.nodes
		.first()
		.ok_or_else(|| StashError::WorkspaceMissingCon(workspace.name.clone()))?;

	let json = serde_json::to_string(&(stash_name, label(&workspace.name)))
		.map_err(StashError::EncodeMark)?;
	let mark = format!("{STASH_MARK}{json}");
	i3.run_command(format!(
		"[con_id={con_id}] mark --add {}; [con_id={con_id}] move scratchpad",
		quote(&mark)
	))?;

	if workspace.focused
		&& let Err(WorkspaceSwitchError::NotFound) = workspace_switch(i3, Direction::Left)
	{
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
pub fn unstash(i3: &mut I3Stream, stash_name: &str, chosen_name: &str) -> Result<(), StashError> {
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
