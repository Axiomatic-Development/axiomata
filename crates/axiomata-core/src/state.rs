//! Moving an axiom between its states: `proposed`, `accepted`, `locked` and `retired`.
//!
//! The rules are stated as Verus specs over [`State`] and [`Command`] and proven (CORE-13,
//! CORE-14). The functions taking names are thin wrappers that parse them first.

use vstd::prelude::*;

verus! {

/// A command that changes an axiom's state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Command {
    Accept,
    Lock,
    Retire,
}

/// Where an axiom is in its life.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum State {
    Proposed,
    Accepted,
    Locked,
    Retired,
}

/// Who wrote an axiom.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    Human,
    Agent,
}

/// Why a command can't move an axiom.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    /// Accepting a locked axiom would unlock it.
    Locked,
    /// Nothing leaves `retired`.
    Retired,
}

/// The state `command` moves an axiom in state `from` to, if it may (CORE-14). Accepting
/// takes a proposed axiom to accepted, locking takes any axiom that isn't retired to locked,
/// and retiring takes any axiom to retired. An axiom already in the target state stays there.
pub open spec fn moves_to(command: Command, from: State) -> Option<State> {
    match command {
        Command::Accept => if from is Proposed || from is Accepted {
            Some(State::Accepted)
        } else {
            None
        },
        Command::Lock => if from is Retired {
            None
        } else {
            Some(State::Locked)
        },
        Command::Retire => Some(State::Retired),
    }
}

/// Whether an axiom waits on a person's review: an agent proposed it and nobody has accepted,
/// locked or retired it yet (CORE-13).
pub open spec fn awaits_review(origin: Origin, state: State) -> bool {
    origin is Agent && state is Proposed
}

/// Where `command` takes an axiom in state `from`, or why it can't (CORE-14). Nothing leaves
/// `retired`, and accepting never unlocks: those are edits for a person.
pub fn step(command: Command, from: State) -> (r: Result<State, Refusal>)
    ensures
        r is Ok <==> moves_to(command, from) is Some,
        r matches Ok(to) ==> moves_to(command, from) == Some(to),
        from is Retired ==> (r is Err || r == Ok::<State, Refusal>(State::Retired)),
        command is Accept && from is Locked ==> r is Err,
{
    match (command, from) {
        (Command::Accept, State::Proposed | State::Accepted) => Ok(State::Accepted),
        (Command::Accept, State::Locked) => Err(Refusal::Locked),
        (Command::Lock, State::Proposed | State::Accepted | State::Locked) => Ok(State::Locked),
        (Command::Retire, _) => Ok(State::Retired),
        (_, State::Retired) => Err(Refusal::Retired),
    }
}

/// Whether an axiom waits on a person's review (CORE-13).
pub fn review_pending(origin: Origin, state: State) -> (r: bool)
    ensures
        r == awaits_review(origin, state),
{
    matches!((origin, state), (Origin::Agent, State::Proposed))
}

/// Once a person accepts, locks or retires an axiom, it no longer needs review, whoever
/// wrote it (CORE-13).
pub proof fn lemma_reviewed_after_any_command(command: Command, origin: Origin, from: State)
    ensures
        moves_to(command, from) matches Some(to) ==> !awaits_review(origin, to),
{
}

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

impl State {
    pub fn parse(name: &str) -> Option<State> {
        match name {
            "proposed" => Some(State::Proposed),
            "accepted" => Some(State::Accepted),
            "locked" => Some(State::Locked),
            "retired" => Some(State::Retired),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            State::Proposed => "proposed",
            State::Accepted => "accepted",
            State::Locked => "locked",
            State::Retired => "retired",
        }
    }
}

impl Origin {
    /// The origin an axiom names. Anything but `agent` is a person's.
    pub fn parse(name: &str) -> Origin {
        if name == "agent" {
            Origin::Agent
        } else {
            Origin::Human
        }
    }
}

/// The state `command` moves an axiom in state `from` to, or why it can't, by [`step`]
/// (CORE-14).
pub fn transition(command: Command, from: &str) -> Result<&'static str, String> {
    let Some(from) = State::parse(from) else {
        return Err(format!("unknown state `{from}`"));
    };
    match step(command, from) {
        Ok(to) => Ok(to.name()),
        Err(Refusal::Locked) => Err(
            "it is locked; accepting it would unlock it. Edit its `state` by hand and run `axiomata lock` to approve that"
                .into(),
        ),
        Err(Refusal::Retired) => Err("it is retired".into()),
    }
}
