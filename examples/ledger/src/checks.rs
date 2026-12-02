//! Example and property checks for the ledger's axioms.

use crate::axioms::*;
use crate::ledger::*;
use axiomata::proptest::prelude::*;

/// Small account range, so generated transactions share accounts often.
impl Arbitrary for AccountId {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;
    fn arbitrary_with(_: ()) -> Self::Strategy {
        (0u32..8).prop_map(AccountId).boxed()
    }
}

/// Any entry at all, including zero amounts, so `Transaction::new` gets bad input too.
impl Arbitrary for Entry {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;
    fn arbitrary_with(_: ()) -> Self::Strategy {
        (any::<AccountId>(), any::<bool>(), 0u64..1_000)
            .prop_map(|(account, debit, amount)| Entry {
                account,
                side: if debit { Side::Debit } else { Side::Credit },
                amount,
            })
            .boxed()
    }
}

/// Valid transactions, built from transfers so they balance.
impl Arbitrary for Transaction {
    type Parameters = ();
    type Strategy = BoxedStrategy<Self>;
    fn arbitrary_with(_: ()) -> Self::Strategy {
        prop::collection::vec(
            (any::<AccountId>(), any::<AccountId>(), 1u64..1_000_000),
            1..5,
        )
        .prop_map(|transfers| {
            let entries = transfers
                .into_iter()
                .flat_map(|(from, to, amount)| {
                    [
                        Entry {
                            account: to,
                            side: Side::Debit,
                            amount,
                        },
                        Entry {
                            account: from,
                            side: Side::Credit,
                            amount,
                        },
                    ]
                })
                .collect();
            Transaction::new(entries).expect("transfers always balance")
        })
        .boxed()
    }
}

fn ledger_of(txs: Vec<Transaction>) -> Ledger {
    let mut ledger = Ledger::new();
    for t in txs {
        ledger.post(t);
    }
    ledger
}

#[axiomata::property(LEDGER_1)]
fn constructed_transactions_balance(entries: Vec<Entry>) {
    if let Ok(t) = Transaction::new(entries) {
        prop_assert_eq!(t.debits(), t.credits());
    }
}

#[axiomata::example(LEDGER_1)]
fn unbalanced_transaction_is_rejected() {
    let result = Transaction::new(vec![Entry::debit(1, 100), Entry::credit(2, 90)]);
    assert_eq!(
        result,
        Err(TransactionError::Unbalanced {
            debits: 100,
            credits: 90
        })
    );
}

#[axiomata::property(LEDGER_2)]
fn trial_balance_is_zero(txs: Vec<Transaction>) {
    let mut ledger = Ledger::new();
    for t in txs {
        ledger.post(t);
        prop_assert_eq!(ledger.trial_balance(), 0);
    }
}

#[axiomata::property(LEDGER_3)]
fn posting_is_append_only(txs: Vec<Transaction>, next: Transaction) {
    let mut ledger = ledger_of(txs);
    let before = ledger.transactions().to_vec();
    ledger.post(next);
    prop_assert_eq!(&ledger.transactions()[..before.len()], &before[..]);
}

#[axiomata::property(LEDGER_4)]
fn posting_changes_balance_by_net(txs: Vec<Transaction>, next: Transaction, account: AccountId) {
    let mut ledger = ledger_of(txs);
    let before = ledger.balance(account);
    let net = next.net(account);
    ledger.post(next);
    prop_assert_eq!(ledger.balance(account), before + net);
}
