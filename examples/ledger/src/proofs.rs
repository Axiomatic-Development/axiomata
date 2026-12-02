//! Kani proofs: checked for every input within their bounds, not a sample.
//! Run with `cargo kani` (the `axiomata` command does this when Kani is installed).

use crate::axioms::*;

#[axiomata::proof(LEDGER_1)]
#[kani::unwind(4)]
fn two_entry_transactions_balance() {
    use crate::ledger::*;
    let entries = vec![
        Entry {
            account: AccountId(kani::any()),
            side: Side::Debit,
            amount: kani::any(),
        },
        Entry {
            account: AccountId(kani::any()),
            side: Side::Credit,
            amount: kani::any(),
        },
    ];
    if let Ok(t) = Transaction::new(entries) {
        assert_eq!(t.debits(), t.credits());
    }
}
