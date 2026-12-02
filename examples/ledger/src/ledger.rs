//! A minimal double-entry ledger.
//!
//! LEDGER-1 is enforced by construction: `Transaction`'s fields are private, so
//! the only way to make one is `Transaction::new`, which rejects unbalanced entries.

use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AccountId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Debit,
    Credit,
}

/// One line of a transaction. Amounts are integer minor units (STACK-2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Entry {
    pub account: AccountId,
    pub side: Side,
    pub amount: u64,
}

impl Entry {
    pub fn debit(account: u32, amount: u64) -> Self {
        Entry {
            account: AccountId(account),
            side: Side::Debit,
            amount,
        }
    }

    pub fn credit(account: u32, amount: u64) -> Self {
        Entry {
            account: AccountId(account),
            side: Side::Credit,
            amount,
        }
    }
}

// TODO: remove `repr(u8)` once past Kani 0.68. It works around a Kani crash: without it
// the niche used by `Result<_, TransactionError>` doesn't fit in u64 (model-checking/kani#5024).
#[derive(Debug, Clone, PartialEq, Eq)]
#[repr(u8)]
pub enum TransactionError {
    Empty,
    ZeroAmount,
    Unbalanced { debits: u128, credits: u128 },
}

/// A balanced set of entries. Can only be built through [`Transaction::new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Transaction {
    entries: Vec<Entry>,
}

impl Transaction {
    pub fn new(entries: Vec<Entry>) -> Result<Self, TransactionError> {
        if entries.is_empty() {
            return Err(TransactionError::Empty);
        }
        if entries.iter().any(|e| e.amount == 0) {
            return Err(TransactionError::ZeroAmount);
        }
        let t = Transaction { entries };
        let (debits, credits) = (t.debits(), t.credits());
        if debits != credits {
            return Err(TransactionError::Unbalanced { debits, credits });
        }
        Ok(t)
    }

    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }

    fn total(&self, side: Side) -> u128 {
        self.entries
            .iter()
            .filter(|e| e.side == side)
            .map(|e| e.amount as u128)
            .sum()
    }

    pub fn debits(&self) -> u128 {
        self.total(Side::Debit)
    }

    pub fn credits(&self) -> u128 {
        self.total(Side::Credit)
    }

    /// This transaction's effect on an account: debits minus credits.
    pub fn net(&self, account: AccountId) -> i128 {
        self.entries
            .iter()
            .filter(|e| e.account == account)
            .map(|e| match e.side {
                Side::Debit => e.amount as i128,
                Side::Credit => -(e.amount as i128),
            })
            .sum()
    }
}

/// An append-only list of transactions.
#[derive(Debug, Default, Clone)]
pub struct Ledger {
    transactions: Vec<Transaction>,
}

impl Ledger {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn post(&mut self, t: Transaction) {
        self.transactions.push(t);
    }

    pub fn transactions(&self) -> &[Transaction] {
        &self.transactions
    }

    pub fn accounts(&self) -> BTreeSet<AccountId> {
        self.transactions
            .iter()
            .flat_map(|t| t.entries().iter().map(|e| e.account))
            .collect()
    }

    /// Debits minus credits for an account, over all transactions.
    pub fn balance(&self, account: AccountId) -> i128 {
        self.transactions.iter().map(|t| t.net(account)).sum()
    }

    /// Sum of every account's balance.
    pub fn trial_balance(&self) -> i128 {
        self.accounts().into_iter().map(|a| self.balance(a)).sum()
    }
}
