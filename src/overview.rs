//! Layout overview: a full-screen overlay per output that draws the i3
//! container tree of each visible workspace as nested, labelled boxes, with a
//! scaled-down snapshot of each visible window inside its box.
//!
//! The real windows are never resized or moved; the snapshots are copied once
//! from the window images the compositor already keeps (X Composite) and
//! scaled with XRender. Clicking a box focuses that container. Escape, q or
//! a (the key of the $mod+Shift+a trigger) closes the overview.
//!
//! This module only depends on `i3_ipc` and `x11rb`, so it can be split out
//! into its own binary: call `run()`.

use i3_ipc::reply::{Node, NodeLayout, NodeType};
use i3_ipc::I3Stream;
use std::error::Error;
use x11rb::connection::Connection;
use x11rb::protocol::composite::ConnectionExt as _;
use x11rb::protocol::render::{
	self, ConnectionExt as _, CreatePictureAux, PictOp, Pictformat, Transform,
};
use x11rb::protocol::xproto::{
	ChangeGCAux, ConnectionExt as _, CreateGCAux, CreateWindowAux, EventMask, Gcontext, GrabMode,
	GrabStatus, MapState, Rectangle, Visualid, Window, WindowClass,
};
use x11rb::protocol::Event;
use x11rb::rust_connection::RustConnection;

type Result<T> = std::result::Result<T, Box<dyn Error + Send + Sync>>;

#[derive(thiserror::Error, Debug)]
enum OverviewError {
	#[error("the X server has no screen {0}")]
	NoScreen(usize),
	#[error("the X server reports keycodes from {min} to {max}")]
	KeycodeRange { min: u8, max: u8 },
	#[error("no picture format for the root visual")]
	NoRootFormat,
	#[error("no format for frame visual")]
	NoFrameFormat,
}

/// Padding between a box's border and its children.
const PAD: i32 = 8;
/// Height of the label band at the top of each box.
const LABEL: i32 = 16;
/// Space between sibling boxes.
const GAP: i32 = 4;
/// Border thickness of a box, and of the focused box.
const BORDER: i32 = 2;
const FOCUS_BORDER: i32 = 4;

const BACKGROUND: u32 = 0x101418;
const LABEL_TEXT: u32 = 0xffffff;
const FOCUSED: u32 = 0xffffff;
/// Containers with a single container child: invisible in i3 itself.
const REDUNDANT: u32 = 0xff3030;
/// Box colors by nesting depth.
const DEPTH_COLORS: [u32; 6] = [0x268bd2, 0x2aa198, 0x859900, 0xb58900, 0xd33682, 0x6c71c4];

#[derive(Clone, Copy, Debug)]
struct Rect {
	x: i32,
	y: i32,
	w: i32,
	h: i32,
}

impl Rect {
	fn inset(self, left: i32, top: i32, right: i32, bottom: i32) -> Rect {
		Rect {
			x: self.x + left,
			y: self.y + top,
			w: (self.w - left - right).max(0),
			h: (self.h - top - bottom).max(0),
		}
	}

	fn contains(self, x: i32, y: i32) -> bool {
		x >= self.x && y >= self.y && x < self.x + self.w && y < self.y + self.h
	}

	fn from_i3(r: &i3_ipc::reply::Rect) -> Rect {
		Rect { x: r.x as i32, y: r.y as i32, w: r.width as i32, h: r.height as i32 }
	}
}

/// One box to draw, in overlay coordinates.
struct DrawBox {
	rect: Rect,
	con_id: usize,
	label: String,
	color: u32,
	focused: bool,
	/// For windows: the X client window and where to draw its snapshot.
	window: Option<(u32, Rect)>,
}

/// Show the overview and block until it is closed.
pub fn run() -> Result<()> {
	let mut i3 = I3Stream::conn_sub(&[])?;
	let tree = i3.get_tree()?;
	let workspaces = i3.get_workspaces()?;

	// The visible workspace of each output, with the output's rect.
	let mut screens = Vec::new();
	for output in tree.nodes.iter().filter(|n| n.node_type == NodeType::Output) {
		let Some(name) = &output.name else { continue };
		if name.starts_with("__") {
			continue;
		}
		let visible = workspaces.iter().find(|w| w.visible && &w.output == name);
		let workspace = visible.and_then(|v| find_node(output, v.id));
		if let Some(workspace) = workspace {
			screens.push((Rect::from_i3(&output.rect), workspace));
		}
	}
	if screens.is_empty() {
		return Ok(());
	}

	let (conn, screen_num) = RustConnection::connect(None)?;
	let screen = conn
		.setup()
		.roots
		.get(screen_num)
		.ok_or(OverviewError::NoScreen(screen_num))?;
	let root = screen.root;
	let root_depth = screen.root_depth;
	let root_visual = screen.root_visual;

	let formats = conn.render_query_pict_formats()?.reply()?;
	let root_format =
		format_for_visual(&formats, root_visual).ok_or(OverviewError::NoRootFormat)?;

	let font = conn.generate_id()?;
	let have_font = conn.open_font(font, b"fixed")?.check().is_ok();

	let mut overlays = Vec::new();
	for (output_rect, workspace) in &screens {
		let mut boxes = Vec::new();
		// The workspace box fills the whole output, up to the screen edges.
		let area = Rect { x: 0, y: 0, w: output_rect.w, h: output_rect.h };
		layout(workspace, area, 0, &mut boxes);

		let window = conn.generate_id()?;
		conn.create_window(
			root_depth,
			window,
			root,
			output_rect.x as i16,
			output_rect.y as i16,
			output_rect.w as u16,
			output_rect.h as u16,
			0,
			WindowClass::INPUT_OUTPUT,
			0,
			&CreateWindowAux::new()
				.override_redirect(1)
				.background_pixel(BACKGROUND)
				.event_mask(EventMask::EXPOSURE | EventMask::BUTTON_PRESS | EventMask::KEY_PRESS),
		)?;

		// Draw everything once into a backing pixmap; Expose just copies it.
		let pixmap = conn.generate_id()?;
		conn.create_pixmap(root_depth, pixmap, window, output_rect.w as u16, output_rect.h as u16)?;
		let picture = conn.generate_id()?;
		conn.render_create_picture(picture, pixmap, root_format, &CreatePictureAux::new())?;
		let gc = conn.generate_id()?;
		let mut gc_aux = CreateGCAux::new().foreground(LABEL_TEXT).graphics_exposures(0);
		if have_font {
			gc_aux = gc_aux.font(font);
		}
		conn.create_gc(gc, pixmap, &gc_aux)?;

		fill(&conn, picture, BACKGROUND, Rect { x: 0, y: 0, w: output_rect.w, h: output_rect.h })?;
		for b in &boxes {
			draw_box(&conn, &formats, picture, pixmap, gc, have_font, b)?;
		}

		conn.map_window(window)?;
		overlays.push((window, pixmap, gc, *output_rect, boxes));
	}
	conn.flush()?;

	// Take the keyboard so Escape/q/a reach us. i3 may still hold it while
	// the trigger keys are down, so retry for a moment.
	let Some(&(first, ..)) = overlays.first() else {
		return Ok(());
	};
	for _ in 0..50 {
		let status = conn
			.grab_keyboard(false, first, x11rb::CURRENT_TIME, GrabMode::ASYNC, GrabMode::ASYNC)?
			.reply()?
			.status;
		if status == GrabStatus::SUCCESS {
			break;
		}
		std::thread::sleep(std::time::Duration::from_millis(10));
	}
	let close_keys = keycodes_for(&conn, &[0xff1b /* Escape */, 0x71 /* q */, 0x61 /* a */])?;

	let mut focus_con = None;
	loop {
		match conn.wait_for_event()? {
			Event::Expose(e) => {
				if let Some((window, pixmap, gc, rect, _)) =
					overlays.iter().find(|o| o.0 == e.window)
				{
					conn.copy_area(*pixmap, *window, *gc, 0, 0, 0, 0, rect.w as u16, rect.h as u16)?;
					conn.flush()?;
				}
			}
			Event::KeyPress(e) if close_keys.contains(&e.detail) => break,
			Event::ButtonPress(e) => {
				if let Some((.., boxes)) = overlays.iter().find(|o| o.0 == e.event) {
					let (x, y) = (e.event_x as i32, e.event_y as i32);
					// Boxes are pushed parents first, so the last hit is the deepest.
					focus_con = boxes.iter().rev().find(|b| b.rect.contains(x, y)).map(|b| b.con_id);
				}
				break;
			}
			_ => {}
		}
	}

	for (window, pixmap, gc, ..) in &overlays {
		conn.destroy_window(*window)?;
		conn.free_pixmap(*pixmap)?;
		conn.free_gc(*gc)?;
	}
	conn.flush()?;

	if let Some(con_id) = focus_con {
		i3.run_command(format!("[con_id={con_id}] focus"))?;
	}
	Ok(())
}

fn find_node(node: &Node, id: usize) -> Option<&Node> {
	if node.id == id {
		return Some(node);
	}
	node.nodes.iter().find_map(|n| find_node(n, id))
}

/// Lay out `node` and its descendants inside `drawn`, appending boxes.
fn layout(node: &Node, drawn: Rect, depth: usize, out: &mut Vec<DrawBox>) {
	layout_inner(node, drawn, depth, false, out)
}

fn layout_inner(
	node: &Node,
	drawn: Rect,
	depth: usize,
	only_child_of_workspace: bool,
	out: &mut Vec<DrawBox>,
) {
	let is_window = node.window.is_some() && node.nodes.is_empty();
	let layout_letter = match node.layout {
		NodeLayout::SplitH => "H",
		NodeLayout::SplitV => "V",
		NodeLayout::Tabbed => "T",
		NodeLayout::Stacked => "S",
		_ => "?",
	};
	// Invisible in i3 itself: a container wrapping a single container, or
	// a container that is its workspace's only child.
	let redundant = node.node_type == NodeType::Con
		&& !is_window
		&& (matches!(node.nodes.as_slice(), [only] if !only.nodes.is_empty())
			|| only_child_of_workspace);

	let label = match node.node_type {
		NodeType::Workspace => format!(
			"workspace {} [{}]",
			node.name.as_deref().unwrap_or("?"),
			layout_letter
		),
		_ if is_window => node.name.clone().unwrap_or_default(),
		_ if redundant => format!("{layout_letter}  ({})  redundant wrapper", node.nodes.len()),
		_ => format!("{layout_letter}  ({})", node.nodes.len()),
	};
	let color = if redundant { REDUNDANT } else { DEPTH_COLORS[depth % DEPTH_COLORS.len()] };
	let inner = drawn.inset(PAD, LABEL + PAD / 2, PAD, PAD);

	out.push(DrawBox {
		rect: drawn,
		con_id: node.id,
		label,
		color,
		focused: node.focused,
		// The snapshot includes i3's own title bar, so it fills the whole box.
		window: if is_window { node.window.map(|w| (w as u32, drawn)) } else { None },
	});

	if is_window || inner.w < 24 || inner.h < 24 {
		return;
	}

	let slots = child_slots(node, inner);
	let sole = node.node_type == NodeType::Workspace && node.nodes.len() == 1;
	for (child, slot) in node.nodes.iter().zip(slots) {
		layout_inner(child, slot.inset(GAP, GAP, GAP, GAP), depth + 1, sole, out);
	}

	// Floating windows of a workspace, placed by their real position.
	if node.node_type == NodeType::Workspace {
		for floating in &node.floating_nodes {
			for child in &floating.nodes {
				if let Some(slot) = map_rect(&node.rect, &floating.rect, inner) {
					layout(child, slot, depth + 1, out);
				}
			}
		}
	}
}

/// Where each child of `node` goes inside `inner`: proportional to the real
/// layout for splits, side by side (tabbed) or stacked (stacked) for tabs,
/// since only one tab of those has a real position on screen.
fn child_slots(node: &Node, inner: Rect) -> Vec<Rect> {
	let n = node.nodes.len() as i32;
	if n == 0 {
		return Vec::new();
	}
	let equal = |horizontal: bool| -> Vec<Rect> {
		(0..n)
			.map(|i| {
				if horizontal {
					let x0 = inner.x + inner.w * i / n;
					let x1 = inner.x + inner.w * (i + 1) / n;
					Rect { x: x0, y: inner.y, w: x1 - x0, h: inner.h }
				} else {
					let y0 = inner.y + inner.h * i / n;
					let y1 = inner.y + inner.h * (i + 1) / n;
					Rect { x: inner.x, y: y0, w: inner.w, h: y1 - y0 }
				}
			})
			.collect()
	};
	match node.layout {
		NodeLayout::Tabbed => equal(true),
		NodeLayout::Stacked => equal(false),
		_ => {
			let mapped: Option<Vec<Rect>> =
				node.nodes.iter().map(|c| map_rect(&node.rect, &c.rect, inner)).collect();
			mapped.unwrap_or_else(|| equal(node.layout != NodeLayout::SplitV))
		}
	}
}

/// Map `child` (a real rect inside `parent`) proportionally into `target`.
/// None if the real rects are unusable, e.g. zero-sized hidden containers.
fn map_rect(parent: &i3_ipc::reply::Rect, child: &i3_ipc::reply::Rect, target: Rect) -> Option<Rect> {
	if parent.width <= 0 || parent.height <= 0 || child.width <= 0 || child.height <= 0 {
		return None;
	}
	let sx = target.w as f64 / parent.width as f64;
	let sy = target.h as f64 / parent.height as f64;
	let x0 = target.x + ((child.x - parent.x) as f64 * sx).round() as i32;
	let y0 = target.y + ((child.y - parent.y) as f64 * sy).round() as i32;
	let x1 = target.x + ((child.x + child.width - parent.x) as f64 * sx).round() as i32;
	let y1 = target.y + ((child.y + child.height - parent.y) as f64 * sy).round() as i32;
	let r = Rect { x: x0, y: y0, w: x1 - x0, h: y1 - y0 };
	let fits = r.w > 0
		&& r.h > 0 && r.x >= target.x - 1
		&& r.y >= target.y - 1
		&& r.x + r.w <= target.x + target.w + 1
		&& r.y + r.h <= target.y + target.h + 1;
	fits.then_some(r)
}

fn draw_box(
	conn: &RustConnection,
	formats: &render::QueryPictFormatsReply,
	picture: render::Picture,
	pixmap: u32,
	gc: Gcontext,
	have_font: bool,
	b: &DrawBox,
) -> Result<()> {
	if let Some((client, area)) = b.window {
		// A window is just its snapshot: the image already has i3's title bar,
		// so an outline and label would duplicate it. Only windows without an
		// image (hidden tabs) fall through to a labelled box.
		if let Ok(true) = draw_snapshot(conn, formats, picture, client, area) {
			return Ok(());
		}
	}

	let color = if b.focused { FOCUSED } else { b.color };
	let t = if b.focused { FOCUS_BORDER } else { BORDER };
	let r = b.rect;
	fill(conn, picture, color, Rect { x: r.x, y: r.y, w: r.w, h: t })?;
	fill(conn, picture, color, Rect { x: r.x, y: r.y + r.h - t, w: r.w, h: t })?;
	fill(conn, picture, color, Rect { x: r.x, y: r.y, w: t, h: r.h })?;
	fill(conn, picture, color, Rect { x: r.x + r.w - t, y: r.y, w: t, h: r.h })?;

	if have_font && r.w > 16 {
		// The "fixed" font is 6 pixels wide; clip the label to the box.
		let max_chars = ((r.w - 2 * PAD) / 6).max(0) as usize;
		let text: Vec<u8> = b
			.label
			.chars()
			.map(|c| if c.is_ascii() && !c.is_ascii_control() { c as u8 } else { b'?' })
			.take(max_chars.min(255))
			.collect();
		let band = Rect { x: r.x + t, y: r.y + t, w: (r.w - 2 * t).max(0), h: LABEL };
		fill(conn, picture, color, band)?;
		conn.change_gc(gc, &ChangeGCAux::new().foreground(0x000000).background(color))?;
		conn.image_text8(pixmap, gc, (r.x + PAD) as i16, (r.y + t + LABEL - 4) as i16, &text)?;
	}
	Ok(())
}

/// Copy the current image of `client`'s frame, scaled, into `area`.
/// Returns whether there was an image to draw.
fn draw_snapshot(
	conn: &RustConnection,
	formats: &render::QueryPictFormatsReply,
	dest: render::Picture,
	client: Window,
	area: Rect,
) -> Result<bool> {
	if area.w <= 0 || area.h <= 0 {
		return Ok(false);
	}
	// i3 reparents clients into a frame window; the compositor redirects
	// the frame, so that's where the image lives.
	let frame = conn.query_tree(client)?.reply()?.parent;
	let attrs = conn.get_window_attributes(frame)?.reply()?;
	if attrs.map_state != MapState::VIEWABLE {
		return Ok(false);
	}
	let geometry = conn.get_geometry(frame)?.reply()?;
	let format = format_for_visual(formats, attrs.visual).ok_or(OverviewError::NoFrameFormat)?;

	let pixmap = conn.generate_id()?;
	conn.composite_name_window_pixmap(frame, pixmap)?.check()?;
	let source = conn.generate_id()?;
	conn.render_create_picture(source, pixmap, format, &CreatePictureAux::new())?.check()?;

	// Keep the aspect ratio, centered in the area.
	let (sw, sh) = (geometry.width as f64, geometry.height as f64);
	let scale = (area.w as f64 / sw).min(area.h as f64 / sh);
	let (dw, dh) = ((sw * scale) as i32, (sh * scale) as i32);
	let (dx, dy) = (area.x + (area.w - dw) / 2, area.y + (area.h - dh) / 2);

	// The transform maps destination pixels to source pixels.
	let fixed = |v: f64| (v * 65536.0) as i32;
	conn.render_set_picture_transform(
		source,
		Transform {
			matrix11: fixed(1.0 / scale),
			matrix12: 0,
			matrix13: 0,
			matrix21: 0,
			matrix22: fixed(1.0 / scale),
			matrix23: 0,
			matrix31: 0,
			matrix32: 0,
			matrix33: fixed(1.0),
		},
	)?;
	conn.render_set_picture_filter(source, b"bilinear", &[])?;
	conn.render_composite(
		PictOp::SRC,
		source,
		x11rb::NONE,
		dest,
		0,
		0,
		0,
		0,
		dx as i16,
		dy as i16,
		dw as u16,
		dh as u16,
	)?;
	conn.render_free_picture(source)?;
	conn.free_pixmap(pixmap)?;
	Ok(true)
}

fn fill(conn: &RustConnection, picture: render::Picture, rgb: u32, r: Rect) -> Result<()> {
	if r.w <= 0 || r.h <= 0 {
		return Ok(());
	}
	let channel = |shift: u32| (((rgb >> shift) & 0xff) as u16) * 0x0101;
	conn.render_fill_rectangles(
		PictOp::SRC,
		picture,
		render::Color { red: channel(16), green: channel(8), blue: channel(0), alpha: 0xffff },
		&[Rectangle { x: r.x as i16, y: r.y as i16, width: r.w as u16, height: r.h as u16 }],
	)?;
	Ok(())
}

fn format_for_visual(formats: &render::QueryPictFormatsReply, visual: Visualid) -> Option<Pictformat> {
	formats
		.screens
		.iter()
		.flat_map(|s| &s.depths)
		.flat_map(|d| &d.visuals)
		.find(|v| v.visual == visual)
		.map(|v| v.format)
}

/// Keycodes that produce any of `keysyms` (unshifted).
fn keycodes_for(conn: &RustConnection, keysyms: &[u32]) -> Result<Vec<u8>> {
	let setup = conn.setup();
	let (min, max) = (setup.min_keycode, setup.max_keycode);
	let count = max
		.checked_sub(min)
		.and_then(|d| d.checked_add(1))
		.ok_or(OverviewError::KeycodeRange { min, max })?;
	let mapping = conn.get_keyboard_mapping(min, count)?.reply()?;
	let per = mapping.keysyms_per_keycode.max(1) as usize;
	Ok(mapping
		.keysyms
		.chunks(per)
		.zip(min..=max)
		.filter(|(syms, _)| syms.first().is_some_and(|s| keysyms.contains(s)))
		.map(|(_, keycode)| keycode)
		.collect())
}
