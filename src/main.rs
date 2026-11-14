#![feature(error_generic_member_access)]
use i3_ipc::{event, reply, I3Stream, I3IPC};
use nix::sys::memfd::memfd_create;
use nix::sys::memfd::MemFdCreateFlag;
use std::backtrace::Backtrace;
use std::cmp;
use std::error::Error;
use std::fs::File;
use std::io;
use std::io::Seek;
use std::io::SeekFrom;
use std::io::Write;
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};

mod overview;
mod select;

/// Open the layout overview on its own thread, unless it's already open.
fn open_overview() {
	static OPEN: AtomicBool = AtomicBool::new(false);
	if OPEN.swap(true, Ordering::SeqCst) {
		return;
	}
	std::thread::spawn(|| {
		if let Err(e) = overview::run() {
			eprintln!("Layout overview failed: {}", e);
		}
		OPEN.store(false, Ordering::SeqCst);
	});
}

fn main() -> () {
	let mut i3 = I3Stream::conn_sub(&[event::Subscribe::Binding])
		.expect("Failed to connect event listener to i3/sway ipc");

	let mut i3c =
		I3Stream::conn_sub(&[]).expect("Failed to connect command dispatcher to i3/sway ipc");

	println!("running!");
	loop {
		// Binding events are decoded here rather than by i3_ipc, which drops
		// the con_id field our i3 adds.
		let (kind, payload) = i3.decode_msg().expect("failed to read event");
		if kind != BINDING_EVENT {
			continue;
		}
		let event: BindingEvent = match serde_json::from_slice(&payload) {
			Ok(e) => e,
			Err(e) => {
				eprintln!("Unreadable binding event: {}", e);
				continue;
			}
		};
		for command in nops(&event.binding.command) {
			match command {
				"nop workspace-stash-unstash" => stash_workspace(&mut i3c)
					.unwrap_or_else(|e| eprintln!("Failed to stash workspace: {}", e)),
				"nop workspace-switcher-right" => workspace_switch(&mut i3c, Direction::Right)
					.unwrap_or_else(|e| eprintln!("Failed to switch workspace: {}", e)),
				"nop workspace-switcher-left" => workspace_switch(&mut i3c, Direction::Left)
					.unwrap_or_else(|e| eprintln!("Failed to switch workspace: {}", e)),
				"nop workspace-move-right" => workspace_move(&mut i3c, Direction::Right)
					.unwrap_or_else(|e| eprintln!("Failed to move workspace: {}", e)),
				"nop workspace-move-left" => workspace_move(&mut i3c, Direction::Left)
					.unwrap_or_else(|e| eprintln!("Failed to move workspace: {}", e)),
				"nop window-pop-right" => window_pop_right(&mut i3c)
					.unwrap_or_else(|e| eprintln!("Failed to pop window: {}", e)),
				"nop scratchpad-show" => scratchpad_show(&mut i3c)
					.unwrap_or_else(|e| eprintln!("Failed to show scratchpad: {}", e)),
				"nop layout-overview" => open_overview(),
				"nop select-toggle" => select::toggle(&mut i3c, event.con_id)
					.unwrap_or_else(|e| eprintln!("Failed to toggle selection: {}", e)),
				"nop select-clear" => select::clear(&mut i3c)
					.unwrap_or_else(|e| eprintln!("Failed to clear selection: {}", e)),
				"nop select-group" => select::group(&mut i3c)
					.unwrap_or_else(|e| eprintln!("Failed to group selection: {}", e)),
				c if c.starts_with("nop select-container ") => {
					match select::Kind::parse(&c["nop select-container ".len()..]) {
						Some(kind) => select::container(&mut i3c, kind)
							.unwrap_or_else(|e| eprintln!("Failed to make container: {}", e)),
						None => eprintln!("Unknown container kind: {}", c),
					}
				}
				_ => (),
			}
		}
	}
}

/// The binding event type: event messages have the high bit set.
const BINDING_EVENT: u32 = (1 << 31) | 5;

#[derive(serde::Deserialize)]
struct BindingEvent {
	binding: BindingCommand,
	/// The container the binding acted on: the clicked one for mouse
	/// bindings, else the focused one. Only sent by our patched i3.
	#[serde(default)]
	con_id: Option<usize>,
}

#[derive(serde::Deserialize)]
struct BindingCommand {
	command: String,
}

/// The nop commands in a binding's command chain, e.g. the "nop foo" in
/// "mark --add bar, nop foo". Other commands in the chain have already been
/// run by i3.
fn nops(command: &str) -> Vec<&str> {
	command
		.split([',', ';'])
		.map(str::trim)
		.filter(|c| c.starts_with("nop "))
		.collect()
}

#[derive(thiserror::Error, Debug)]
enum StashWorkspaceError {
	#[error("Failed to command i3: {0}")]
	I3Error(#[source] io::Error),

	#[error("Failed to prompt with dmenu: {0}")]
	DmenuError(#[source] DmenuError<io::Error>),

	#[error("focused workspace was not found in tree")]
	FocusedWorkspaceNotInTree,
	#[error("focused workspace did not have a Con child")]
	WorkspaceMissingCon,
	#[error("dmenu did not produce a name")]
	Aborted
}


enum MyErrorReal {
    Foo(Backtrace),
    Bar(Backtrace),
}

enum MyError {
    Foo,
    Bar,
}

impl From<MyError> for MyErrorReal {
    fn from(error: MyError) -> MyErrorReal {
        match error {
            MyError::Foo => MyErrorReal::Foo(Backtrace::capture()),
            MyError::Bar => MyErrorReal::Bar(Backtrace::capture()),
        }
    }
}
/// Prefix of the mark that records a stash on its container. The rest of the
/// mark is a JSON array of the stash name and the name of the workspace it was
/// stashed from. Keeping this in i3's tree rather than in deepsixr lets stashes
/// outlive a restart of deepsixr (or an in-place restart of i3). The leading
/// underscore keeps i3 from drawing the mark in title bars.
const STASH_MARK: &str = "_deepsixr-stash:";

/// A stashed workspace, as recorded by its mark.
struct Stash {
	con_id: usize,
	mark: String,
	name: String,
	workspace: String,
}

fn stashes(tree: &reply::Node) -> Vec<Stash> {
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

fn stash_workspace(i3: &mut I3Stream) -> Result<(), StashWorkspaceError> {
	let workspaces = i3.get_workspaces().map_err(StashWorkspaceError::I3Error)?;
	let workspace = workspaces
		.iter()
		.find(|w| w.focused)
		.expect("No focused workspace was found");
	let stashes = stashes(&i3.get_tree().map_err(StashWorkspaceError::I3Error)?);

	let stash_name = dmenu("stash or unstash:", |f| {
		f.write(workspace.name.as_bytes())?;
		f.write(b"\n")?;
		for stash in &stashes {
			f.write(stash.name.as_bytes())?;
			f.write(b"\n")?;
		}
		Ok(())
	})
	.map_err(StashWorkspaceError::DmenuError)
	.and_then(|x| x.ok_or(StashWorkspaceError::Aborted))?;

	if let Some(stash) = stashes.iter().find(|s| s.name == stash_name) {
		let workspace_name = dmenu("unstash as:", |f| {
			f.write(stash.workspace.as_bytes())?;
			f.write(b"\n")?;
			f.write(stash.name.as_bytes())?;
			f.write(b"\n")?;
			Ok(())
		})
		.map_err(StashWorkspaceError::DmenuError)
		.and_then(|x| x.ok_or(StashWorkspaceError::Aborted))?;

		let con_id = stash.con_id;
		i3.run_command(format!(
			"[con_id={con_id}] move to workspace {}; [con_id={con_id}] floating disable; unmark {}",
			quote(&workspace_name),
			quote(&stash.mark),
		))
		.map_err(StashWorkspaceError::I3Error)?;

		i3.run_command(format!("workspace {}", quote(&workspace_name)))
			.map_err(StashWorkspaceError::I3Error)?;
	} else {


		i3.run_command(format!("[con_id={}] split toggle", workspace.id))
			.map_err(StashWorkspaceError::I3Error)?;
		let root = i3.get_tree().map_err(StashWorkspaceError::I3Error)?;

		let &reply::Node { id: con_id, .. } = find_in_tree(&root, workspace.id)
			.ok_or(StashWorkspaceError::FocusedWorkspaceNotInTree)?
			.nodes
			.get(0)
			.ok_or(StashWorkspaceError::WorkspaceMissingCon)?;

		let mark = format!(
			"{STASH_MARK}{}",
			serde_json::to_string(&(&stash_name, &workspace.name)).expect("strings serialize")
		);
		i3.run_command(format!(
			"[con_id={con_id}] mark --add {}; [con_id={con_id}] move scratchpad",
			quote(&mark)
		))
		.map_err(StashWorkspaceError::I3Error)?;

      if let Err(WorkspaceSwitchError::NotFound) = workspace_switch(i3, Direction::Left) {
         let _ = workspace_switch(i3, Direction::Right);
      }
	}
	Ok(())
}

/// i3's `scratchpad show` without criteria, except that stashed workspaces are
/// never brought up. i3 would otherwise cycle through them along with the
/// ordinary scratchpad windows, since a stash is a scratchpad container too.
///
/// While any scratchpad window is visible, i3 only hides, focuses or fetches
/// visible ones, and stashes are never visible, so the command is passed on
/// unchanged. Otherwise i3 would show the first container on __i3_scratch;
/// here the first one that isn't a stash is shown instead, by criteria.
fn scratchpad_show(i3: &mut I3Stream) -> io::Result<()> {
	let tree = i3.get_tree()?;
	let workspaces = all_workspaces(&tree);

	let visible = workspaces
		.iter()
		.filter(|ws| ws.name.as_deref() != Some("__i3_scratch"))
		.flat_map(|ws| &ws.floating_nodes)
		.any(|f| f.scratchpad_state != reply::ScratchpadState::None);
	if visible {
		i3.run_command("scratchpad show")?;
		return Ok(());
	}

	let stashed = stashes(&tree).iter().map(|s| s.con_id).collect::<Vec<_>>();
	let next = workspaces
		.iter()
		.find(|ws| ws.name.as_deref() == Some("__i3_scratch"))
		.into_iter()
		.flat_map(|scratch| &scratch.floating_nodes)
		.filter(|f| !f.nodes.iter().any(|n| stashed.contains(&n.id)))
		// i3 matches the criteria against the floating container's child.
		.find_map(|f| f.nodes.first());
	if let Some(next) = next {
		i3.run_command(format!("[con_id={}] scratchpad show", next.id))?;
	}
	Ok(())
}

fn all_workspaces(node: &reply::Node) -> Vec<&reply::Node> {
	if node.node_type == reply::NodeType::Workspace {
		return vec![node];
	}
	node.nodes.iter().flat_map(all_workspaces).collect()
}

#[derive(thiserror::Error, Debug)]
enum DmenuError<E: Error> {
	#[error("Failed to write to memfd using provided writer: {0}")]
	WriterError(#[source] E),
	#[error("Failed to flush writes to memfd: {0}")]
	FlushError(#[source] io::Error),
	#[error("Failed to seek memfd: {0}")]
	SeekError(#[source] io::Error),
	#[error("Failed to open memfd: {0}")]
	FailedToOpenMemfd(#[source] nix::errno::Errno),
	#[error("Failed to capture output of dmenu: {0}")]
	CommandError(#[source] io::Error),
}

fn dmenu<F, E, R>(prompt: &str, writer: F) -> Result<Option<String>, DmenuError<E>>
where
	E: Error,
	F: FnOnce(&mut dyn Write) -> Result<R, E>,
{
	let mut mem = File::from(
		memfd_create(c"dmenu-stdin", MemFdCreateFlag::empty())
			.map_err(DmenuError::FailedToOpenMemfd)?,
	);

	writer(&mut mem).map_err(DmenuError::WriterError)?;
	mem.flush().map_err(DmenuError::FlushError)?;
	mem.seek(SeekFrom::Start(0))
		.map_err(DmenuError::SeekError)?;

	let o = Command::new("dmenu")
		.stdin(mem)
		.args(["-b", "-i", "-p", prompt])
		.output()
		.map_err(DmenuError::CommandError)?;

	if o.status.success() {
		let raw_response = String::from_utf8_lossy(&o.stdout);
		let response = raw_response.trim();
		if response.is_empty() {
			Ok(None)
		}
		else {
			Ok(Some(response.to_string()))
		}
	}
	else {
		Ok(None)
	}
}

fn find_in_tree(node: &reply::Node, id: usize) -> Option<&reply::Node> {
	if node.id == id {
		Some(node)
	} else {
		node.nodes.iter().find_map(|node| find_in_tree(node, id))
	}
}

#[derive(PartialEq)]
enum Direction {
	Left,
	Right,
}

#[derive(thiserror::Error, Debug)]
enum WorkspaceSwitchError {
	#[error("Failed to command i3: {0}")]
	I3Error(#[source] io::Error),

	#[error("No adjacent workspace found in the chosen direction")]
	NotFound,
}

fn workspace_switch(i3: &mut I3Stream, direction: Direction) -> Result<(), WorkspaceSwitchError> {
	let workspaces = i3.get_workspaces().map_err(WorkspaceSwitchError::I3Error)?;
	let adjacent = if direction == Direction::Left {
		// We don't attempt to create leftward workspaces
		find_adjacent_workspace(workspaces.iter().rev(), false)
	} else {
		find_adjacent_workspace(workspaces.iter(), true)
	};
	match adjacent {
		None => Err(WorkspaceSwitchError::NotFound),
		Some(AdjacentWorkspace::Num(num)) => {
			i3.run_command(format!("workspace number {}", num))
				.map_err(WorkspaceSwitchError::I3Error)?;
			Ok(())
		}
		Some(AdjacentWorkspace::Name(name)) => {
			i3.run_command(format!("workspace {}", name))
				.map_err(WorkspaceSwitchError::I3Error)?;
			Ok(())
		}
	}
}

/// Move the focused workspace one step left or right among the workspaces on
/// its output by swapping its number with the neighbor's. Any label after the
/// number is kept, e.g. "4:spotify" next to "2" becomes "2:spotify" and "4".
/// Does nothing if either workspace has no number or there is no neighbor.
fn workspace_move(i3: &mut I3Stream, direction: Direction) -> io::Result<()> {
	let workspaces = i3.get_workspaces()?;
	let Some(focused) = workspaces.iter().find(|w| w.focused) else {
		return Ok(());
	};
	let on_output = workspaces
		.iter()
		.filter(|w| w.output == focused.output)
		.collect::<Vec<_>>();
	let Some(index) = on_output.iter().position(|w| w.id == focused.id) else {
		return Ok(());
	};
	let neighbor = match direction {
		Direction::Left => index.checked_sub(1).and_then(|i| on_output.get(i)),
		Direction::Right => on_output.get(index + 1),
	};
	let Some(neighbor) = neighbor else {
		return Ok(());
	};

	let (Some((num, label)), Some((neighbor_num, neighbor_label))) =
		(split_number(&focused.name), split_number(&neighbor.name))
	else {
		return Ok(());
	};
	if num == neighbor_num {
		return Ok(());
	}

	// Rename through a temporary name, since e.g. "1" and "2" would otherwise
	// collide halfway through the swap. A non-numeric name sorts last, which
	// is harmless because it only exists until the end of this command.
	let temporary = "deepsixr-workspace-move";
	i3.run_command(format!(
		"rename workspace {} to {}; rename workspace {} to {}; rename workspace {} to {}",
		quote(&focused.name),
		quote(temporary),
		quote(&neighbor.name),
		quote(&format!("{num}{neighbor_label}")),
		quote(temporary),
		quote(&format!("{neighbor_num}{label}")),
	))?;
	Ok(())
}

/// Move the focused window to a new workspace just right of the focused one on
/// the same output, and follow it there. The new workspace gets the smallest
/// unused number between the focused workspace and its right neighbor. If
/// there is no free number in that gap (or the focused workspace has no
/// number), it gets the next number after all existing ones instead, which
/// puts it after the other numbered workspaces on this output.
fn window_pop_right(i3: &mut I3Stream) -> io::Result<()> {
	let tree = i3.get_tree()?;
	match find_focused(&tree) {
		Some(node) if matches!(node.node_type, reply::NodeType::Con | reply::NodeType::FloatingCon) => {}
		// Nothing to pop: an empty workspace (or something odd) has focus.
		_ => return Ok(()),
	}

	let workspaces = i3.get_workspaces()?;
	let Some(focused) = workspaces.iter().find(|w| w.focused) else {
		return Ok(());
	};
	let used = workspaces
		.iter()
		.filter(|w| w.num >= 0)
		.map(|w| w.num)
		.collect::<Vec<_>>();
	let max = used.iter().copied().max().unwrap_or(0);

	let in_gap = (focused.num >= 0)
		.then(|| {
			let upper = workspaces
				.iter()
				.filter(|w| w.output == focused.output && w.num > focused.num)
				.map(|w| w.num)
				.min()
				.unwrap_or(i32::MAX);
			(focused.num + 1..upper).find(|n| !used.contains(n))
		})
		.flatten();
	let target = in_gap.unwrap_or(max + 1);

	// A new workspace is created on the focused output.
	i3.run_command(format!(
		"move container to workspace number {target}; workspace number {target}"
	))?;
	Ok(())
}

fn find_focused(node: &reply::Node) -> Option<&reply::Node> {
	if node.focused {
		return Some(node);
	}
	node.nodes
		.iter()
		.chain(node.floating_nodes.iter())
		.find_map(find_focused)
}

/// Split a workspace name into its leading number and the rest, the way i3
/// derives a workspace's number. Returns None for unnumbered workspaces.
fn split_number(name: &str) -> Option<(u32, &str)> {
	let digits = name.bytes().take_while(u8::is_ascii_digit).count();
	let num = name[..digits].parse::<u32>().ok()?;
	(num <= i32::MAX as u32).then_some((num, &name[digits..]))
}

/// Quote a string for use as an argument in an i3 command.
fn quote(s: &str) -> String {
	format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

enum AdjacentWorkspace<'a> {
	Num(i32),
	Name(&'a String),
}

fn find_adjacent_workspace<'a>(
	mut workspaces: impl Iterator<Item = &'a reply::Workspace>,
	suggest: bool,
) -> Option<AdjacentWorkspace<'a>> {
	let mut max = 0;
	let mut focused_output = Option::<&String>::None;

	// Start aggregating max workspace number
	for &reply::Workspace {
		num,
		focused,
		ref output,
		..
	} in &mut workspaces
	{
		max = cmp::max(max, num);

		// when we find the focused output, we can start looking for the next adjacent workspace
		if focused {
			focused_output = Some(output);
			break;
		}
	}

	if let Some(focused_output) = focused_output {
		// Continue aggregating max workspace number
		// look for the next workspace on the focused output, it will be adjacent to the focused workspace.
		for &reply::Workspace {
			num,
			ref name,
			ref output,
			..
		} in workspaces
		{
			max = cmp::max(max, num);
			if focused_output == output {
				// When we find the adjacent workspace it may be a numeric workspace
				// or it may have a string name and its number will be -1
				if num >= 0 {
					return Some(AdjacentWorkspace::Num(num));
				} else {
					return Some(AdjacentWorkspace::Name(name));
				}
			}
		}

		// No adjacent workspace was found, but we know what number that
		// workspace would've had. If the caller opted to "suggest" then
		// we return that number as if we'd found it.
		suggest.then(|| AdjacentWorkspace::Num(max + 1))
	} else {
		// No focused workspace, bailout
		None
	}
}
