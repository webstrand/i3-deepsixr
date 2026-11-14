//! Window selection, kept as marks named sel_<con_id> and shown by
//! recoloring the title. Other commands can act on all of it through
//! [con_mark="^sel_"].
//!
//!   nop select-toggle            add/remove the window the binding acted on:
//!                                the clicked one for a mouse binding (which
//!                                never moves focus), else the focused one
//!   nop select-clear             empty the selection
//!   nop select-group             wrap the selection in a new container, in
//!                                the place of its first window
//!   nop select-container KIND    KIND is h, v, stacking or tabbed. Put the
//!                                focused window and the selection into a new
//!                                container of that kind where the focused
//!                                window is, then clear the selection. With no
//!                                selection (or no focused tiled window) this
//!                                is just the normal split/layout command.

use i3_ipc::{reply, I3Stream};
use reply::{Node, NodeLayout, NodeType};
use std::io;

// i3 only quotes with "", so the markup uses ''.
const HL: &str = "<span background='#FF00FF' foreground='#000000'> ● %title </span>";

const CLICK_MARK: &str = "_sel_click";

/// Run a command chain, reporting any part that failed.
fn run(i3: &mut I3Stream, cmd: &str) -> io::Result<()> {
	for r in i3.run_command(cmd)? {
		if !r.success {
			eprintln!("select: {}: {}", r.error.as_deref().unwrap_or("failed"), cmd);
		}
	}
	Ok(())
}

fn has_mark(node: &Node, f: impl Fn(&str) -> bool) -> bool {
	node.marks.as_ref().is_some_and(|m| m.0.iter().any(|m| f(m)))
}

fn children(node: &Node) -> impl Iterator<Item = &Node> {
	node.nodes.iter().chain(node.floating_nodes.iter())
}

/// Every node under (and including) `node`, in tree order.
fn walk<'a>(node: &'a Node, out: &mut Vec<&'a Node>) {
	out.push(node);
	for c in children(node) {
		walk(c, out);
	}
}

fn all(node: &Node) -> Vec<&Node> {
	let mut out = Vec::new();
	walk(node, &mut out);
	out
}

/// The nodes from `node` down to the one with `id`, both included.
fn path_to(node: &Node, id: usize) -> Option<Vec<&Node>> {
	if node.id == id {
		return Some(vec![node]);
	}
	children(node).find_map(|c| {
		let mut p = path_to(c, id)?;
		p.insert(0, node);
		Some(p)
	})
}

fn is_window(node: &Node) -> bool {
	node.window.is_some() && node.nodes.is_empty()
}

/// Selected con_ids in tree order.
fn selected(tree: &Node) -> Vec<usize> {
	all(tree)
		.into_iter()
		.filter(|n| has_mark(n, |m| m.starts_with("sel_")))
		.map(|n| n.id)
		.collect()
}

/// Commands that drop the selection highlight and marks for `ids`.
/// title_format goes first: it outlives the mark.
fn unselect(ids: &[usize]) -> String {
	let mut out = String::from("[con_mark=\"^sel_\"] title_format \"%title\"");
	for id in ids {
		out += &format!("; unmark sel_{id}");
	}
	out
}

pub fn clear(i3: &mut I3Stream) -> io::Result<()> {
	let ids = selected(&i3.get_tree()?);
	if ids.is_empty() {
		return Ok(());
	}
	run(i3, &unselect(&ids))
}

/// Toggle `target`, the con the binding acted on (the binding event's con_id).
/// Without it (an i3 that doesn't send con_id), a window the binding marked
/// _sel_click, else the focused con.
pub fn toggle(i3: &mut I3Stream, target: Option<usize>) -> io::Result<()> {
	let tree = i3.get_tree()?;
	let nodes = all(&tree);
	let mut cmd = String::new();
	let clicked = nodes.iter().find(|n| has_mark(n, |m| m == CLICK_MARK));
	if clicked.is_some() {
		cmd += &format!("unmark {CLICK_MARK}; ");
	}
	let target = target
		.and_then(|id| nodes.iter().find(|n| n.id == id))
		.or(clicked)
		.or_else(|| nodes.iter().find(|n| n.focused));
	let Some(target) = target else {
		return Ok(());
	};
	// The focused window counts as already selected: starting a selection by
	// Ctrl+clicking another window selects both.
	if selected(&tree).is_empty() {
		if let Some(f) = nodes.iter().find(|n| n.focused && is_window(n)) {
			if f.id != target.id {
				cmd += &format!("[con_id={0}] mark --add sel_{0}, title_format \"{HL}\"; ", f.id);
			}
		}
	}
	let id = target.id;
	if has_mark(target, |m| m == format!("sel_{id}")) {
		cmd += &format!("[con_id={id}] unmark sel_{id}, title_format \"%title\"");
	} else {
		cmd += &format!("[con_id={id}] mark --add sel_{id}, title_format \"{HL}\"");
	}
	run(i3, &cmd)
}

#[derive(Clone, Copy, PartialEq)]
enum Axis {
	X,
	Y,
}

fn along(r: &reply::Rect, axis: Axis) -> (isize, isize) {
	match axis {
		Axis::X => (r.x, r.y),
		Axis::Y => (r.y, r.x),
	}
}

/// `ids` sorted in the order they'd appear along `axis`. Y (vertical splits,
/// stacked) is top to bottom, then left to right; X (horizontal splits,
/// tabbed) is left to right, then top to bottom. Cons on different outputs go
/// by the outputs' positions in that same order, and cons on different
/// workspaces of one output go by the workspaces' order on it (as i3bar shows
/// them); position on screen only decides within a workspace. Tree order
/// breaks ties, e.g. between tabs.
fn by_position(tree: &Node, axis: Axis, ids: &[usize]) -> Vec<usize> {
	let outputs: Vec<&Node> = tree.nodes.iter().filter(|n| n.node_type == NodeType::Output).collect();
	let mut rank: Vec<&Node> = outputs.clone();
	// The scratchpad lives on the __i3 output: put it last.
	rank.sort_by_key(|o| (o.name.as_deref() == Some("__i3"), along(&o.rect, axis)));

	let mut keyed = Vec::new();
	for out in &outputs {
		let o = rank.iter().position(|r| r.id == out.id).unwrap_or(0);
		let content = out.nodes.iter().filter(|n| n.node_type == NodeType::Con);
		for (w, ws) in content.flat_map(|c| c.nodes.iter().enumerate()) {
			for n in all(ws) {
				if ids.contains(&n.id) {
					keyed.push(((o, w, along(&n.rect, axis)), n.id));
				}
			}
		}
	}
	keyed.sort_by_key(|(k, _)| *k);
	keyed.into_iter().map(|(_, id)| id).collect()
}

/// Commands that move the cons in `order` (which includes `anchor`) next to
/// `anchor`, which is already where they should go, so that they end up side
/// by side in that order. Moving to a mark lands right after the marked con,
/// so anything before `anchor` is placed by putting the first one after
/// `anchor` and swapping the two, then chaining after it.
fn arrange(anchor: usize, order: &[usize]) -> String {
	let k = order.iter().position(|&id| id == anchor).unwrap_or(0);
	let (before, after) = order.split_at_checked(k).unwrap_or((order, &[]));
	let mut out = format!("[con_id={anchor}] mark --add _sel_anchor");
	if let Some(first) = before.first() {
		out += &format!("; [con_id={first}] move container to mark _sel_anchor");
		out += &format!("; [con_id={anchor}] swap container with con_id {first}");
		for (prev, id) in before.iter().zip(before.iter().skip(1)) {
			out += &format!("; [con_id={prev}] mark --add _sel_prev");
			out += &format!("; [con_id={id}] move container to mark _sel_prev; unmark _sel_prev");
		}
	}
	// Each move lands just after the anchor, so go in reverse.
	for id in after.iter().skip(1).rev() {
		out += &format!("; [con_id={id}] move container to mark _sel_anchor");
	}
	out + "; unmark _sel_anchor"
}

pub fn group(i3: &mut I3Stream) -> io::Result<()> {
	let tree = i3.get_tree()?;
	let ids = selected(&tree);
	let Some(&first) = ids.first() else {
		return Ok(());
	};
	// Split along the direction the first window's siblings already run, so
	// the group takes its place without turning the layout sideways.
	let parent = path_to(&tree, first).and_then(|p| p.iter().rev().nth(1).copied());
	let (dir, axis) = match parent.map(|p| &p.layout) {
		Some(NodeLayout::SplitV | NodeLayout::Stacked) => ("v", Axis::Y),
		_ => ("h", Axis::X),
	};
	let ids_sorted = by_position(&tree, axis, &ids);
	let Some((anchor, rest)) = ids_sorted.split_first() else {
		return Ok(());
	};
	let mut cmd = format!("[con_id={anchor}] split {dir}, mark --add _sel_group");
	// Each move lands just after the anchor, so go in reverse to keep order.
	for id in rest.iter().rev() {
		cmd += &format!("; [con_id={id}] move container to mark _sel_group");
	}
	cmd += "; unmark _sel_group";
	cmd += &format!("; {}", unselect(&ids));
	run(i3, &cmd)
}

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
	H,
	V,
	Stacking,
	Tabbed,
}

impl Kind {
	pub fn parse(s: &str) -> Option<Kind> {
		Some(match s {
			"h" => Kind::H,
			"v" => Kind::V,
			"stacking" => Kind::Stacking,
			"tabbed" => Kind::Tabbed,
			_ => return None,
		})
	}

	/// The split that wraps the focused window.
	fn split(self) -> &'static str {
		match self {
			Kind::H => "split h",
			_ => "split v",
		}
	}

	/// The layout to give the new container after the split, if any.
	fn layout(self) -> Option<&'static str> {
		match self {
			Kind::Stacking => Some("layout stacking"),
			Kind::Tabbed => Some("layout tabbed"),
			_ => None,
		}
	}

	/// The plain command when there's nothing to gather.
	fn fallback(self) -> &'static str {
		self.layout().unwrap_or(self.split())
	}

	/// The layout to give a focused container itself.
	fn own(self) -> &'static str {
		match self {
			Kind::H => "layout splith",
			Kind::V => "layout splitv",
			Kind::Stacking => "layout stacking",
			Kind::Tabbed => "layout tabbed",
		}
	}

	/// The direction windows run in: stacked tabs run top to bottom, tabbed
	/// ones left to right.
	fn axis(self) -> Axis {
		match self {
			Kind::H | Kind::Tabbed => Axis::X,
			Kind::V | Kind::Stacking => Axis::Y,
		}
	}
}

/// Whether `node` holds a window that isn't one of `moving`.
fn live(node: &Node, moving: &[usize]) -> bool {
	all(node).iter().any(|n| is_window(n) && !moving.contains(&n.id))
}

pub fn container(i3: &mut I3Stream, kind: Kind) -> io::Result<()> {
	let tree = i3.get_tree()?;
	let ids = selected(&tree);
	let Some(path) = all(&tree).into_iter().find(|n| n.focused).and_then(|f| path_to(&tree, f.id)) else {
		return Ok(());
	};
	let Some((&focused, ancestors)) = path.split_last() else {
		return Ok(());
	};
	let focus = focused.id;
	let floating = path.iter().any(|n| n.node_type == NodeType::FloatingCon);

	let others: Vec<usize> = ids.iter().copied().filter(|&id| id != focus).collect();
	let mut with_focus = vec![focus];
	with_focus.extend(&others);
	// The focused window and the rest of the selection, in screen order.
	let order = by_position(&tree, kind.axis(), &with_focus);
	let others = by_position(&tree, kind.axis(), &others);

	if floating || focused.node_type == NodeType::Workspace {
		// A focused workspace or floating window: the usual command.
		return run(i3, kind.fallback());
	}

	if let Some(child) = focused.nodes.first() {
		// A focused container: change its own layout. "layout" acts on the
		// parent of its target, so target a child to keep focus where it is.
		let mut cmd = format!("[con_id={}] {}", child.id, kind.own());
		if !others.is_empty() {
			// Add the selection to the end of the container. Moving to a mark
			// on a window lands right after it; on a split container it would
			// land inside that container's focused child instead.
			let last = focused.nodes.last().filter(|n| n.nodes.is_empty()).map_or(focus, |n| n.id);
			cmd += &format!("; [con_id={last}] mark --add _sel_anchor");
			for id in others.iter().rev() {
				cmd += &format!("; [con_id={id}] move container to mark _sel_anchor");
			}
			cmd += "; unmark _sel_anchor";
			cmd += &format!("; {}", unselect(&ids));
		}
		cmd += &format!("; [con_id={focus}] focus");
		return run(i3, &cmd);
	}

	// A focused window.
	if others.is_empty() {
		run(i3, kind.fallback())?;
		// The focused window was the whole selection, so it's been used up.
		if !ids.is_empty() {
			run(i3, &unselect(&ids))?;
		}
		return Ok(());
	}

	// Collapse the wrappers around the focused window. Treating the selected
	// windows as already moved out, climb from the focused window while its
	// parent holds nothing else with a window in it, stopping below the
	// workspace. That gives the outermost such wrapper (or the focused window
	// itself) and that wrapper's parent.
	let mut outer = focus;
	let mut parent = None;
	for p in ancestors.iter().rev() {
		if p.node_type == NodeType::Workspace || children(p).filter(|c| live(c, &others)).count() != 1 {
			parent = Some(p.id);
			break;
		}
		outer = p.id;
	}

	// One command chain, so i3 renders it all at once.
	let mut cmd = String::new();
	if let (true, Some(parent)) = (outer != focus, parent) {
		// Put the focused window where the outermost wrapper is: moving to a
		// mark on a container lands after its focused child, which is that
		// wrapper. The emptied wrappers close once the selection moves out.
		cmd += &format!("[con_id={parent}] mark --add _sel_parent; ");
		cmd += &format!("[con_id={focus}] move container to mark _sel_parent; unmark _sel_parent; ");
	}
	// Wrap the focused window in a new container, move the selection in
	// around it in screen order, and focus the container so these keys can
	// keep tweaking it.
	cmd += &format!("[con_id={focus}] {}", kind.split());
	if let Some(layout) = kind.layout() {
		cmd += &format!("; [con_id={focus}] {layout}");
	}
	cmd += &format!("; {}", arrange(focus, &order));
	cmd += &format!("; {}", unselect(&ids));
	cmd += &format!("; [con_id={focus}] focus; focus parent");
	run(i3, &cmd)?;

	// If the new container ended up as its workspace's only child (e.g. the
	// whole workspace was selected), it's a useless wrapper for a split: give
	// the workspace that orientation and move the windows up into it.
	// Tabbed/stacked keep the container: i3 can't make a workspace with
	// children tabbed in place, and wraps them in one container itself.
	if matches!(kind, Kind::H | Kind::V) {
		let tree = i3.get_tree()?;
		let Some(path) = path_to(&tree, focus) else {
			return Ok(());
		};
		let Some(ws) = path.iter().find(|n| n.node_type == NodeType::Workspace) else {
			return Ok(());
		};
		if let [wrapper] = ws.nodes.as_slice() {
			if !wrapper.nodes.is_empty() {
				let kids: Vec<usize> = wrapper.nodes.iter().map(|n| n.id).collect();
				// With one child, "split" changes the workspace's own
				// orientation. Moving to a mark on the workspace lands after
				// its focused child, the wrapper; the rest join the focused
				// window in the wrapper's order, and the emptied wrapper
				// closes.
				let ws = ws.id;
				let cmd = format!(
					"[con_id={ws}] {}; [con_id={ws}] mark --add _sel_parent; \
					 [con_id={focus}] move container to mark _sel_parent; unmark _sel_parent; \
					 {}; [con_id={focus}] focus; focus parent",
					kind.split(),
					arrange(focus, &kids),
				);
				run(i3, &cmd)?;
			}
		}
	}
	Ok(())
}
