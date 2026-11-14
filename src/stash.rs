//! Stashing whole workspaces into the scratchpad, as the daemon's
//! workspace-stash and workspace-unstash tick commands. All state lives in
//! marks in i3's tree, which is also where a front end, such as a rofi script,
//! reads the stashes from.

use crate::{
	Direction, WorkspaceSwitchError, find_in_tree, number_right_of_focused, quote, split_number,
	workspace_switch,
};
use i3_ipc::{reply, I3Stream};
use std::io;

/// Prefix of the mark that records a stash on its container. The rest of the
/// mark is a JSON array of the stash name and the label of the workspace it
/// was stashed from, which front ends may offer as a name to unstash as;
/// workspace numbers are not kept, since unstashing picks a new one. Keeping this in i3's tree rather than in deepsixr lets stashes
/// outlive a restart of deepsixr (or an in-place restart of i3). The leading
/// underscore keeps i3 from drawing the mark in title bars.
const STASH_MARK: &str = "_deepsixr-stash:";

/// A stashed workspace, as recorded by its mark.
pub struct Stash {
	pub con_id: usize,
	mark: String,
	/// A label, never empty.
	name: String,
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
				Ok((name, _from)) => stashes.push(Stash {
					con_id: node.id,
					mark: mark.clone(),
					name,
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
	#[error("no workspace is named {0:?}")]
	NoSuchWorkspace(String),
	#[error("no workspace has focus")]
	NoFocusedWorkspace,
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

/// Move a workspace's tiled contents, layout included, into the scratchpad as
/// one container, stashed under the label of `stash_name`. `split toggle` on a
/// workspace with several children makes i3 wrap them all in a new container;
/// with one child, that child is moved as is. Without a workspace name, the
/// focused workspace is stashed. If the workspace had focus, focus moves to
/// its neighbor.
pub fn stash(
	i3: &mut I3Stream,
	workspace_name: Option<&str>,
	stash_name: &str,
) -> Result<(), StashError> {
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
	let mut workspaces = i3.get_workspaces()?.into_iter();
	let workspace = match workspace_name {
		Some(name) => workspaces
			.find(|w| w.name == name)
			.ok_or_else(|| StashError::NoSuchWorkspace(name.to_string()))?,
		None => workspaces
			.find(|w| w.focused)
			.ok_or(StashError::NoFocusedWorkspace)?,
	};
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
