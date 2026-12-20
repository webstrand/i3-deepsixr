//! Commands sent to the daemon as i3 tick events, e.g.
//! `i3-msg -t send_tick 'deepsixr workspace-stash "4:spotify" "music"'`, or
//! `... workspace-stash "music"` for the focused workspace.
//! i3 sends no event for a `nop` run over IPC, only for one run by a key or
//! mouse binding, but it passes a tick's payload on to every subscriber.
//!
//! A payload is `deepsixr`, a command and its arguments, separated by spaces.
//! An argument may be double-quoted, with `\"` and `\\` escaped as in i3's
//! own commands, to hold spaces.

use crate::stash::{self, StashError};
use i3_ipc::I3Stream;

/// The word that starts every payload meant for deepsixr. Ticks with other
/// payloads, including the empty one i3 sends on subscribing, are ignored.
const PREFIX: &str = "deepsixr";

#[derive(thiserror::Error, Debug, PartialEq)]
pub enum ArgsError {
	#[error("unterminated quote")]
	UnterminatedQuote,
	#[error("unknown escape \\{0}")]
	UnknownEscape(char),
	#[error("trailing backslash")]
	TrailingBackslash,
	#[error("text right after a closing quote")]
	TextAfterQuote,
}

#[derive(thiserror::Error, Debug)]
pub enum TickError {
	#[error("unreadable arguments in {payload:?}: {source}")]
	Args {
		payload: String,
		#[source]
		source: ArgsError,
	},
	#[error("unknown command {0:?}")]
	UnknownCommand(String),
	#[error("{command} takes {expected} arguments, got {got}")]
	Arity {
		command: &'static str,
		expected: &'static str,
		got: usize,
	},
	#[error(transparent)]
	Stash(#[from] StashError),
	#[error("Failed to command i3: {0}")]
	I3(#[from] std::io::Error),
}

/// Run the command in a tick's payload, if it is meant for deepsixr.
pub fn handle(i3: &mut I3Stream, payload: &str) -> Result<(), TickError> {
	let args = split(payload).map_err(|source| TickError::Args {
		payload: payload.to_string(),
		source,
	})?;
	let Some((PREFIX, rest)) = args.split_first().map(|(p, r)| (p.as_str(), r)) else {
		return Ok(());
	};
	let Some((command, args)) = rest.split_first() else {
		return Err(TickError::UnknownCommand(String::new()));
	};
	match command.as_str() {
		"workspace-stash" => match args {
			[name] => Ok(stash::stash(i3, None, name)?),
			[workspace, name] => Ok(stash::stash(i3, Some(workspace), name)?),
			_ => Err(arity("workspace-stash", "1 or 2", args)),
		},
		"workspace-unstash" => match args {
			[name, workspace] => Ok(stash::unstash(i3, name, workspace)?),
			_ => Err(arity("workspace-unstash", "2", args)),
		},
		"workspace-renumber" => match args {
			[] => Ok(crate::workspace_renumber(i3)?),
			_ => Err(arity("workspace-renumber", "0", args)),
		},
		_ => Err(TickError::UnknownCommand(command.clone())),
	}
}

fn arity(command: &'static str, expected: &'static str, args: &[String]) -> TickError {
	TickError::Arity {
		command,
		expected,
		got: args.len(),
	}
}

/// Split a payload into words, unquoting double-quoted ones.
fn split(payload: &str) -> Result<Vec<String>, ArgsError> {
	let mut words = Vec::new();
	let mut chars = payload.chars().peekable();
	loop {
		while chars.next_if(|c| c.is_whitespace()).is_some() {}
		let Some(first) = chars.next() else {
			return Ok(words);
		};
		let mut word = String::new();
		if first == '"' {
			loop {
				match chars.next().ok_or(ArgsError::UnterminatedQuote)? {
					'"' => break,
					'\\' => match chars.next().ok_or(ArgsError::TrailingBackslash)? {
						c @ ('"' | '\\') => word.push(c),
						c => return Err(ArgsError::UnknownEscape(c)),
					},
					c => word.push(c),
				}
			}
			if chars.next_if(|c| !c.is_whitespace()).is_some() {
				return Err(ArgsError::TextAfterQuote);
			}
		} else {
			word.push(first);
			while let Some(c) = chars.next_if(|c| !c.is_whitespace()) {
				word.push(c);
			}
		}
		words.push(word);
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	fn words(payload: &str) -> Vec<String> {
		split(payload).unwrap()
	}

	#[test]
	fn splits_bare_words() {
		assert_eq!(
			words("deepsixr  workspace-stash 4 music"),
			["deepsixr", "workspace-stash", "4", "music"]
		);
	}

	#[test]
	fn unquotes_quoted_words() {
		assert_eq!(
			words(r#"deepsixr workspace-stash "4:my music" "a \"b\" \\c""#),
			["deepsixr", "workspace-stash", "4:my music", r#"a "b" \c"#]
		);
	}

	#[test]
	fn keeps_empty_quoted_words() {
		assert_eq!(words(r#"a "" b"#), ["a", "", "b"]);
	}

	#[test]
	fn rejects_malformed_quoting() {
		assert_eq!(split(r#"a "b"#), Err(ArgsError::UnterminatedQuote));
		assert_eq!(split(r#"a "b\"#), Err(ArgsError::TrailingBackslash));
		assert_eq!(split(r#"a "b\n""#), Err(ArgsError::UnknownEscape('n')));
		assert_eq!(split(r#"a "b"c"#), Err(ArgsError::TextAfterQuote));
	}
}
