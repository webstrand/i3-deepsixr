#![feature(error_generic_member_access)]
use i3_ipc::{event, reply, I3Stream, I3IPC};
use std::backtrace::Backtrace;
use std::cmp;
use std::io;
use std::os::unix::process::CommandExt;
use std::process::Command;
use std::time::{Duration, Instant};
use std::sync::atomic::{AtomicBool, Ordering};

mod overview;
mod select;
mod stash;
mod tick;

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
	let args = std::env::args().collect::<Vec<_>>();
	let (mut i3, mut i3c) = match connect_daemon() {
		Ok(streams) => streams,
		Err(e) => {
			eprintln!("{}", e);
			std::process::exit(1);
		}
	};

	println!("running!");
	loop {
		// Binding events are decoded here rather than by i3_ipc, which drops
		// the con_id field our i3 adds.
		let (kind, payload) = match i3.decode_msg() {
			Ok(msg) => msg,
			// i3 went away without saying why, e.g. it crashed and restarted
			// itself. If it's gone for good, the new process gives up.
			Err(e) => restart(&args, &format!("lost the connection to i3: {}", e)),
		};
		if kind == SHUTDOWN_EVENT {
			match serde_json::from_slice::<ShutdownEvent>(&payload) {
				Ok(ShutdownEvent { change }) if change == "restart" => {
					restart(&args, "i3 is restarting")
				}
				_ => return,
			}
		}
		if kind == TICK_EVENT {
			match serde_json::from_slice::<TickEvent>(&payload) {
				Ok(TickEvent { payload }) => tick::handle(&mut i3c, &payload)
					.unwrap_or_else(|e| eprintln!("Failed to run tick command: {}", e)),
				Err(e) => eprintln!("Unreadable tick event: {}", e),
			}
			continue;
		}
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
				"nop workspace-renumber" => workspace_renumber(&mut i3c)
					.unwrap_or_else(|e| eprintln!("Failed to renumber workspaces: {}", e)),
				"nop scratchpad-show" => scratchpad_show(&mut i3c)
					.unwrap_or_else(|e| eprintln!("Failed to show scratchpad: {}", e)),
				"nop layout-overview" => open_overview(),
				"nop select-toggle" => select::toggle(&mut i3c, event.con_id)
					.unwrap_or_else(|e| eprintln!("Failed to toggle selection: {}", e)),
				"nop select-clear" => select::clear(&mut i3c)
					.unwrap_or_else(|e| eprintln!("Failed to clear selection: {}", e)),
				"nop select-group" => select::group(&mut i3c)
					.unwrap_or_else(|e| eprintln!("Failed to group selection: {}", e)),
				c => {
					if let Some(kind) = c.strip_prefix("nop select-container ") {
						match select::Kind::parse(kind) {
							Some(kind) => select::container(&mut i3c, kind)
								.unwrap_or_else(|e| eprintln!("Failed to make container: {}", e)),
							None => eprintln!("Unknown container kind: {}", c),
						}
					}
				}
			}
		}
	}
}

/// The binding event type: event messages have the high bit set.
const BINDING_EVENT: u32 = (1 << 31) | 5;
const SHUTDOWN_EVENT: u32 = (1 << 31) | 6;
const TICK_EVENT: u32 = (1 << 31) | 7;

#[derive(serde::Deserialize)]
struct TickEvent {
	payload: String,
}

#[derive(serde::Deserialize)]
struct ShutdownEvent {
	/// "restart" or "exit".
	change: String,
}

/// How long a starting deepsixr waits for i3 to accept connections, which it
/// doesn't for a moment while restarting.
const CONNECT_TIMEOUT: Duration = Duration::from_secs(10);

#[derive(thiserror::Error, Debug)]
enum StartupError {
	#[error("Failed to connect event listener to i3/sway ipc: {0}")]
	ConnectListener(#[source] io::Error),

	#[error("Failed to connect command dispatcher to i3/sway ipc: {0}")]
	ConnectDispatcher(#[source] io::Error),
}

/// The daemon's two connections to i3: one subscribed to events, and one to
/// send commands on.
fn connect_daemon() -> Result<(I3Stream, I3Stream), StartupError> {
	let events = connect(&[
		event::Subscribe::Binding,
		event::Subscribe::Shutdown,
		event::Subscribe::Tick,
	])
	.map_err(StartupError::ConnectListener)?;
	let commands = connect(&[]).map_err(StartupError::ConnectDispatcher)?;
	Ok((events, commands))
}

fn connect(events: &[event::Subscribe]) -> io::Result<I3Stream> {
	let deadline = Instant::now() + CONNECT_TIMEOUT;
	loop {
		match I3Stream::conn_sub(events) {
			Err(_) if Instant::now() < deadline => std::thread::sleep(Duration::from_millis(100)),
			result => return result,
		}
	}
}

/// Replace this process with a fresh deepsixr run the same way, so that i3
/// restarting also restarts deepsixr and picks up a rebuilt binary. The
/// program is looked up again by argv[0] for that reason, rather than through
/// /proc/self/exe, which would keep running the old one. All state lives in
/// i3's tree, so nothing is lost.
fn restart(args: &[String], reason: &str) -> ! {
	eprintln!("Restarting: {}", reason);
	let error = match args.split_first() {
		Some((program, rest)) => RestartError::Exec(Command::new(program).args(rest).exec()),
		None => RestartError::NoProgram,
	};
	eprintln!("Failed to restart: {}", error);
	std::process::exit(1);
}

#[derive(thiserror::Error, Debug)]
enum RestartError {
	#[error("{0}")]
	Exec(#[source] io::Error),

	#[error("no program name in argv")]
	NoProgram,
}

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

	let stashed = stash::stashes(&tree).iter().map(|s| s.con_id).collect::<Vec<_>>();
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

/// Move the focused window to a new workspace directly right of the focused
/// one on the same output, and follow it there. The number comes from
/// `number_right_of_focused`, which renumbers the following workspaces when
/// there is no free number between the focused one and its right neighbor.
fn window_pop_right(i3: &mut I3Stream) -> io::Result<()> {
	let tree = i3.get_tree()?;
	match find_focused(&tree) {
		Some(node) if matches!(node.node_type, reply::NodeType::Con | reply::NodeType::FloatingCon) => {}
		// Nothing to pop: an empty workspace (or something odd) has focus.
		_ => return Ok(()),
	}

	let target = number_right_of_focused(i3)?;

	// A new workspace is created on the focused output.
	i3.run_command(format!(
		"move container to workspace number {target}; workspace number {target}"
	))?;
	Ok(())
}

/// Find a number for a new workspace directly right of the focused one on its
/// output, renumbering other workspaces if need be, and return it. See
/// `plan_right_of_focused`.
fn number_right_of_focused(i3: &mut I3Stream) -> io::Result<i32> {
	let workspaces = i3.get_workspaces()?;
	let (num, renames) = plan_right_of_focused(
		&workspaces
			.iter()
			.map(|w| Ws {
				num: w.num,
				name: &w.name,
				output: &w.output,
				focused: w.focused,
			})
			.collect::<Vec<_>>(),
	);
	let commands = renames
		.iter()
		.map(|(from, to)| format!("rename workspace {} to {}", quote(from), quote(to)))
		.collect::<Vec<_>>();
	if !commands.is_empty() {
		i3.run_command(commands.join("; "))?;
	}
	Ok(num)
}

/// The fields of a workspace that `plan_right_of_focused` looks at.
struct Ws<'a> {
	num: i32,
	name: &'a str,
	output: &'a str,
	focused: bool,
}

/// The number for a new workspace directly right of the focused one on its
/// output, and the renames, in order, that free it. The smallest unused number
/// between the focused workspace and its right neighbor is taken if there is
/// one. Otherwise the workspaces numbered from the focused one's number plus
/// one up to the next unused number are each moved up by one, which keeps
/// their order on every output, and the freed number is taken. An unnumbered
/// focused workspace sorts after every numbered one, so no number can follow
/// it; the next number after all existing ones is taken then.
fn plan_right_of_focused(workspaces: &[Ws]) -> (i32, Vec<(String, String)>) {
	let used = workspaces
		.iter()
		.filter(|w| w.num >= 0)
		.map(|w| w.num)
		.collect::<Vec<_>>();
	let max = used.iter().copied().max().unwrap_or(0);
	let Some(focused) = workspaces.iter().find(|w| w.focused && w.num >= 0) else {
		return (max + 1, Vec::new());
	};

	let upper = workspaces
		.iter()
		.filter(|w| w.output == focused.output && w.num > focused.num)
		.map(|w| w.num)
		.min()
		.unwrap_or(i32::MAX);
	if let Some(num) = (focused.num + 1..upper).find(|n| !used.contains(n)) {
		return (num, Vec::new());
	}

	let target = focused.num + 1;
	let free = (target..).find(|n| !used.contains(n)).unwrap_or(i32::MAX);
	let mut shifted = workspaces
		.iter()
		.filter(|w| (target..free).contains(&w.num))
		.filter_map(|w| Some((w, split_number(w.name)?)))
		.collect::<Vec<_>>();
	// Highest first, so that no rename collides with a name still in use.
	shifted.sort_by_key(|(w, _)| cmp::Reverse(w.num));
	let renames = shifted
		.into_iter()
		.map(|(w, (num, label))| (w.name.to_string(), format!("{}{label}", num + 1)))
		.collect();
	(target, renames)
}

/// Number the numbered workspaces 1, 2, 3, … in their current order, keeping
/// any label after the number, e.g. "3", "7:web" and "214" become "1", "2:web"
/// and "3". Unnumbered workspaces are left alone.
pub fn workspace_renumber(i3: &mut I3Stream) -> io::Result<()> {
	let workspaces = i3.get_workspaces()?;
	let renames = plan_renumber(
		&workspaces
			.iter()
			.map(|w| Ws {
				num: w.num,
				name: &w.name,
				output: &w.output,
				focused: w.focused,
			})
			.collect::<Vec<_>>(),
	);
	let commands = renames
		.iter()
		.map(|(from, to)| format!("rename workspace {} to {}", quote(from), quote(to)))
		.collect::<Vec<_>>();
	if !commands.is_empty() {
		i3.run_command(commands.join("; "))?;
	}
	Ok(())
}

/// The renames, in order, that number the numbered workspaces 1, 2, 3, … by
/// their current numbers. Every workspace whose name changes goes through a
/// temporary name first, since its new name may still be taken by another
/// workspace, e.g. "2" by a "2:web" that becomes "3:web".
fn plan_renumber(workspaces: &[Ws]) -> Vec<(String, String)> {
	let mut numbered = workspaces
		.iter()
		.filter(|w| w.num >= 0)
		.filter_map(|w| Some((w, split_number(w.name)?.1)))
		.collect::<Vec<_>>();
	// Stable, so workspaces sharing a number keep i3's order.
	numbered.sort_by_key(|(w, _)| w.num);
	let changes = numbered
		.iter()
		.enumerate()
		.map(|(i, (w, label))| (w.name.to_string(), format!("{}{label}", i + 1)))
		.filter(|(from, to)| from != to)
		.collect::<Vec<_>>();

	let temporary = |i: usize| format!("deepsixr-renumber-{i}");
	let to_temporary = changes
		.iter()
		.enumerate()
		.map(|(i, (from, _))| (from.clone(), temporary(i)));
	let from_temporary = changes
		.iter()
		.enumerate()
		.map(|(i, (_, to))| (temporary(i), to.clone()));
	to_temporary.chain(from_temporary).collect()
}

#[cfg(test)]
mod tests {
	use super::*;

	/// Workspaces from names, all on one output.
	fn renumber(names: &[&str]) -> Vec<(String, String)> {
		let ws = names
			.iter()
			.map(|&name| Ws {
				num: split_number(name).map_or(-1, |(n, _)| n as i32),
				name,
				output: "A",
				focused: false,
			})
			.collect::<Vec<_>>();
		plan_renumber(&ws)
	}

	#[test]
	fn renumbers_gaps_away_keeping_labels() {
		assert_eq!(
			renumber(&["1", "7:web", "214"]),
			renames(&[
				("7:web", "deepsixr-renumber-0"),
				("214", "deepsixr-renumber-1"),
				("deepsixr-renumber-0", "2:web"),
				("deepsixr-renumber-1", "3"),
			])
		);
	}

	#[test]
	fn leaves_consecutive_numbers_and_unnumbered_workspaces_alone() {
		assert_eq!(renumber(&["1", "2:web", "mail", "3"]), vec![]);
	}

	#[test]
	fn orders_by_number_not_by_list_position() {
		assert_eq!(
			renumber(&["5", "3"]),
			renames(&[
				("3", "deepsixr-renumber-0"),
				("5", "deepsixr-renumber-1"),
				("deepsixr-renumber-0", "1"),
				("deepsixr-renumber-1", "2"),
			])
		);
	}

	#[test]
	fn separates_workspaces_sharing_a_number() {
		assert_eq!(
			renumber(&["2", "2:web"]),
			renames(&[("2", "deepsixr-renumber-0"), ("deepsixr-renumber-0", "1")])
		);
	}

	/// Workspaces from (name, output), the first named `focused` having focus.
	fn plan(workspaces: &[(&str, &str)], focused: &str) -> (i32, Vec<(String, String)>) {
		let ws = workspaces
			.iter()
			.map(|&(name, output)| Ws {
				num: split_number(name).map_or(-1, |(n, _)| n as i32),
				name,
				output,
				focused: name == focused,
			})
			.collect::<Vec<_>>();
		plan_right_of_focused(&ws)
	}

	fn renames(pairs: &[(&str, &str)]) -> Vec<(String, String)> {
		pairs.iter().map(|&(a, b)| (a.into(), b.into())).collect()
	}

	#[test]
	fn takes_a_free_number_in_the_gap() {
		assert_eq!(plan(&[("1", "A"), ("4", "A")], "1"), (2, vec![]));
	}

	#[test]
	fn skips_numbers_used_on_other_outputs() {
		assert_eq!(
			plan(&[("1", "A"), ("2", "B"), ("4", "A")], "1"),
			(3, vec![])
		);
	}

	#[test]
	fn appends_after_the_last_workspace_on_the_output() {
		assert_eq!(plan(&[("1", "A"), ("2", "B")], "1"), (3, vec![]));
	}

	#[test]
	fn shifts_the_following_block_up_by_one() {
		assert_eq!(
			plan(&[("1", "A"), ("2:web", "A"), ("3", "B"), ("5", "A")], "1"),
			(2, renames(&[("3", "4"), ("2:web", "3:web")]))
		);
	}

	#[test]
	fn shifts_only_up_to_the_first_free_number() {
		assert_eq!(
			plan(&[("1", "A"), ("2", "A"), ("4", "A")], "1"),
			(2, renames(&[("2", "3")]))
		);
	}

	#[test]
	fn falls_back_after_all_numbers_for_an_unnumbered_workspace() {
		assert_eq!(
			plan(&[("1", "A"), ("mail", "A"), ("3", "B")], "mail"),
			(4, vec![])
		);
	}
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
	let (digits, rest) = name.split_at_checked(digits)?;
	let num = digits.parse::<u32>().ok()?;
	(num <= i32::MAX as u32).then_some((num, rest))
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
