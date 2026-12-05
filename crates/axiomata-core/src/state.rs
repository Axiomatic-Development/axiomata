//! Moving an axiom between its states: `proposed`, `accepted`, `locked` and `retired`.

/// A command that changes an axiom's state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Command {
    Accept,
    Lock,
    Retire,
}

impl Command {
    pub fn parse(name: &str) -> Option<Command> {
        match name {
            "accept" => Some(Command::Accept),
            "lock" => Some(Command::Lock),
            "retire" => Some(Command::Retire),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Command::Accept => "accept",
            Command::Lock => "lock",
            Command::Retire => "retire",
        }
    }
}

/// The state `command` moves an axiom in state `from` to, or why it can't (CORE-14). Accepting
/// takes a proposed axiom to accepted, locking takes any axiom that isn't retired to locked,
/// and retiring takes any axiom to retired. An axiom already in the target state stays there.
/// Nothing leaves `retired`, and accepting never unlocks: those are edits for a person.
pub fn transition(command: Command, from: &str) -> Result<&'static str, String> {
    match (command, from) {
        (Command::Accept, "proposed" | "accepted") => Ok("accepted"),
        (Command::Accept, "locked") => Err(
            "it is locked; accepting it would unlock it. Edit its `state` by hand and run `axiomata lock` to approve that"
                .into(),
        ),
        (Command::Lock, "proposed" | "accepted" | "locked") => Ok("locked"),
        (Command::Retire, "proposed" | "accepted" | "locked" | "retired") => Ok("retired"),
        (_, "retired") => Err("it is retired".into()),
        (_, other) => Err(format!("unknown state `{other}`")),
    }
}
