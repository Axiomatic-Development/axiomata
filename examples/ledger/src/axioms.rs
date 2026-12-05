//! What must be true of the ledger. Each invariant names the Verus specs in `ledger.rs` that
//! state it; `axiomata check` runs Verus on them, and `axiomata lock` freezes them.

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
        proven_by: [
            crate::ledger::lemma_transaction_balances,
            crate::ledger::Transaction::new,
        ],
        formal: "∀ t ∈ Transactions : Σ debits(t) = Σ credits(t)",
        why: "An unbalanced transaction creates or destroys money.",
    }

    /// The trial balance is always zero: summed over all accounts, balances cancel out.
    pub LEDGER_2: invariant {
        state: locked,
        depends: [LEDGER_1, STACK_1],
        proven_by: [
            crate::ledger::lemma_trial_balance_zero,
            crate::ledger::Ledger::trial_balance,
        ],
        formal: "∀ L : Σ_{a ∈ accounts(L)} balance(L, a) = 0",
        why: "The standard end-to-end sanity check of double-entry bookkeeping.",
    }

    /// Posting is append-only: posting a transaction never changes earlier transactions.
    pub LEDGER_3: invariant {
        state: locked,
        depends: [STACK_1],
        proven_by: [crate::ledger::Ledger::post],
        formal: "∀ L, t : prefix(post(L, t), |L|) = L",
        why: "The history is an audit trail; rewriting it would destroy that.",
    }

    /// Posting changes an account's balance by exactly the transaction's net effect on that account.
    pub LEDGER_4: invariant {
        state: locked,
        depends: [LEDGER_1],
        proven_by: [
            crate::ledger::Ledger::post,
            crate::ledger::Ledger::balance,
            crate::ledger::Transaction::net,
        ],
        formal: "∀ L, t, a : balance(post(L, t), a) = balance(L, a) + net(t, a)",
    }

    /// Every transaction touches at least two distinct accounts.
    pub LEDGER_5: invariant {
        state: accepted,
        origin: agent,
        proven_by: [
            crate::ledger::lemma_transaction_touches_two_accounts,
            crate::ledger::Transaction::new,
        ],
        why: "Proposed while writing Transaction::new: moving money within one account is probably a mistake. Not enforced yet; needs a decision.",
    }

    /// A transaction holds at most `MAX_ENTRIES` (2^62) entries, and so does a ledger in total:
    /// `Transaction::new` refuses a larger transaction, and `Ledger::post` refuses exactly the
    /// postings that would take the ledger past the cap.
    pub LEDGER_6: invariant {
        state: accepted,
        origin: agent,
        depends: [STACK_2],
        proven_by: [
            crate::ledger::Transaction::new,
            crate::ledger::Ledger::post,
            crate::ledger::lemma_ledger_within_cap,
        ],
        formal: "|t| ≤ 2^62 ∧ (post(L, t) fails ⇔ count(L) + |t| > 2^62)",
        why: "Found by Verus while porting the ledger: with no cap, a balance summed in i128 could overflow (2^64 entries of up to 2^64 each). The cap keeps every total in u128 and every balance in i128.",
    }
}
