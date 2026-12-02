//! What must be true of the ledger. Checks live in `checks.rs` and `proofs.rs`.

axiomata::axioms! {
    /// The ledger has a single writer: transactions are posted one at a time, in order.
    pub STACK_1: assumption {
        state: locked,
        why: "Lets every invariant be stated over a sequence of postings, with no interleavings to reason about.",
    }

    /// Amounts are integer minor units (such as cents) held in u64. No floating point anywhere.
    pub STACK_2: assumption {
        state: locked,
        why: "Floating-point rounding would make exact equality of debits and credits impossible.",
    }

    /// Every transaction balances: its total debits equal its total credits.
    pub LEDGER_1: invariant {
        state: locked,
        depends: [STACK_2],
        formal: "∀ t ∈ Transactions : Σ debits(t) = Σ credits(t)",
        why: "An unbalanced transaction creates or destroys money.",
    }

    /// The trial balance is always zero: summed over all accounts, balances cancel out.
    pub LEDGER_2: invariant {
        state: accepted,
        depends: [LEDGER_1, STACK_1],
        formal: "∀ L : Σ_{a ∈ accounts(L)} balance(L, a) = 0",
        why: "The standard end-to-end sanity check of double-entry bookkeeping.",
    }

    /// Posting is append-only: posting a transaction never changes earlier transactions.
    pub LEDGER_3: invariant {
        state: accepted,
        depends: [STACK_1],
        formal: "∀ L, t : prefix(post(L, t), |L|) = L",
        why: "The history is an audit trail; rewriting it would destroy that.",
    }

    /// Posting changes an account's balance by exactly the transaction's net effect on that account.
    pub LEDGER_4: invariant {
        state: accepted,
        depends: [LEDGER_1],
        formal: "∀ L, t, a : balance(post(L, t), a) = balance(L, a) + net(t, a)",
    }

    /// Every transaction touches at least two distinct accounts.
    pub LEDGER_5: invariant {
        origin: agent,
        why: "Proposed while writing Transaction::new: moving money within one account is probably a mistake. Not enforced yet; needs a decision.",
    }
}
