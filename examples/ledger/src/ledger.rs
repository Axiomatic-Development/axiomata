//! A minimal double-entry ledger, verified with Verus.
//!
//! The specs below are what the ledger's axioms claim (see `axioms.rs`): Verus proves the
//! implementation meets them for every input, and `axiomata lock` freezes them. Function
//! bodies and lemma proofs are free to change; specs are not.

use std::collections::BTreeSet;
use vstd::prelude::*;

verus! {

/// An account, by number.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AccountId(pub u32);

/// Which side of the books an entry is on.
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

/// The sum of the amounts on one side.
pub open spec fn total(es: Seq<Entry>, side: Side) -> int
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else {
        total(es.drop_last(), side) + if es.last().side == side { es.last().amount as int } else { 0 }
    }
}

/// What a transaction must be: not empty, no zero amounts, and balanced (LEDGER-1).
pub open spec fn valid(es: Seq<Entry>) -> bool {
    &&& es.len() > 0
    &&& forall|i: int| 0 <= i < es.len() ==> #[trigger] es[i].amount > 0
    &&& total(es, Side::Debit) == total(es, Side::Credit)
}

/// Whether entries touch at least two distinct accounts (LEDGER-5).
pub open spec fn touches_two_accounts(es: Seq<Entry>) -> bool {
    exists|i: int, j: int|
        #![trigger es[i], es[j]]
        0 <= i < es.len() && 0 <= j < es.len() && es[i].account != es[j].account
}

/// Why entries don't make a transaction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransactionError {
    Empty,
    TooLarge,
    ZeroAmount,
    SingleAccount,
    Unbalanced { debits: u128, credits: u128 },
}

/// A valid set of entries (LEDGER-1, LEDGER-6). Its field is private and its type invariant
/// holds for every value, so the only way to make one is [`Transaction::new`].
pub struct Transaction {
    entries: Vec<Entry>,
}

impl View for Transaction {
    type V = Seq<Entry>;

    closed spec fn view(&self) -> Seq<Entry> {
        self.entries@
    }
}

impl Transaction {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& valid(self.entries@)
        &&& touches_two_accounts(self.entries@)
        &&& self.entries.len() <= MAX_ENTRIES
    }

    pub fn new(entries: Vec<Entry>) -> (r: Result<Transaction, TransactionError>)
        ensures
            r is Ok <==> valid(entries@) && touches_two_accounts(entries@) && entries@.len()
                <= MAX_ENTRIES,
            r matches Ok(t) ==> t@ == entries@,
    {
        if entries.is_empty() {
            return Err(TransactionError::Empty);
        }
        if entries.len() as u64 > MAX_ENTRIES {
            return Err(TransactionError::TooLarge);
        }
        let mut i: usize = 0;
        while i < entries.len()
            invariant
                forall|j: int| 0 <= j < i ==> #[trigger] entries@[j].amount > 0,
            decreases entries.len() - i,
        {
            if entries[i].amount == 0 {
                return Err(TransactionError::ZeroAmount);
            }
            i += 1;
        }
        let first = entries[0].account.0;
        let mut k: usize = 1;
        while k < entries.len() && entries[k].account.0 == first
            invariant
                1 <= k <= entries.len(),
                first == entries@[0].account.0,
                forall|j: int| 0 <= j < k ==> #[trigger] entries@[j].account == entries@[0].account,
            decreases entries.len() - k,
        {
            k += 1;
        }
        if k == entries.len() {
            assert(!touches_two_accounts(entries@)) by {
                assert forall|a: int, b: int| 0 <= a < entries@.len() && 0 <= b < entries@.len()
                    implies #[trigger] entries@[a].account == #[trigger] entries@[b].account by {
                    assert(entries@[a].account == entries@[0].account);
                    assert(entries@[b].account == entries@[0].account);
                }
            }
            return Err(TransactionError::SingleAccount);
        }
        assert(entries@[k as int].account != entries@[0].account);
        let debits = total_of(&entries, Side::Debit);
        let credits = total_of(&entries, Side::Credit);
        if debits != credits {
            return Err(TransactionError::Unbalanced { debits, credits });
        }
        Ok(Transaction { entries })
    }

    pub fn entries(&self) -> (r: &[Entry])
        ensures
            r@ == self@,
            r@.len() <= MAX_ENTRIES,
    {
        proof {
            use_type_invariant(self);
        }
        self.entries.as_slice()
    }

    pub fn debits(&self) -> (r: u128)
        ensures
            r == total(self@, Side::Debit),
    {
        total_of(&self.entries, Side::Debit)
    }

    pub fn net(&self, account: AccountId) -> (r: i128)
        ensures
            r == net(self@, account),
    {
        proof {
            use_type_invariant(self);
        }
        let mut s: i128 = 0;
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                i <= self.entries.len(),
                self.entries.len() <= MAX_ENTRIES,
                s as int == net(self.entries@.take(i as int), account),
                -(i as int * (u64::MAX as int)) <= s as int <= i as int * (u64::MAX as int),
            decreases self.entries.len() - i,
        {
            let e = self.entries[i];
            assert(self.entries@.take(i as int + 1).drop_last() =~= self.entries@.take(i as int));
            proof {
                lemma_fits(i as int + 1);
            }
            if e.account.0 == account.0 {
                match e.side {
                    Side::Debit => s += e.amount as i128,
                    Side::Credit => s -= e.amount as i128,
                }
            }
            i += 1;
        }
        assert(self.entries@.take(self.entries.len() as int) =~= self.entries@);
        s
    }

    pub fn credits(&self) -> (r: u128)
        ensures
            r == total(self@, Side::Credit),
    {
        total_of(&self.entries, Side::Credit)
    }
}

/// LEDGER-1: every transaction balances.
pub proof fn lemma_transaction_balances(tracked t: &Transaction)
    ensures
        valid(t@),
        total(t@, Side::Debit) == total(t@, Side::Credit),
{
    use_type_invariant(t);
}

fn same_side(a: Side, b: Side) -> (r: bool)
    ensures
        r == (a == b),
{
    matches!((a, b), (Side::Debit, Side::Debit) | (Side::Credit, Side::Credit))
}

fn total_of(entries: &[Entry], side: Side) -> (s: u128)
    ensures
        s as int == total(entries@, side),
{
    let mut s: u128 = 0;
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            i <= entries.len(),
            s as int == total(entries@.take(i as int), side),
            s as int <= i as int * (u64::MAX as int),
        decreases entries.len() - i,
    {
        let e = entries[i];
        assert(entries@.take(i as int + 1).drop_last() =~= entries@.take(i as int));
        if same_side(e.side, side) {
            s += e.amount as u128;
        }
        i += 1;
    }
    assert(entries@.take(entries.len() as int) =~= entries@);
    s
}


/// An entry's effect on its account: debits count up, credits down.
pub open spec fn signed(e: Entry) -> int {
    match e.side {
        Side::Debit => e.amount as int,
        Side::Credit => -(e.amount as int),
    }
}

/// The net effect of entries on one account.
pub open spec fn net(es: Seq<Entry>, a: AccountId) -> int
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else {
        net(es.drop_last(), a) + if es.last().account == a { signed(es.last()) } else { 0 }
    }
}

/// An account's balance after a sequence of transactions.
pub open spec fn balance(txs: Seq<Seq<Entry>>, a: AccountId) -> int
    decreases txs.len(),
{
    if txs.len() == 0 {
        0
    } else {
        balance(txs.drop_last(), a) + net(txs.last(), a)
    }
}

/// Every entry of a sequence of transactions, in order.
pub open spec fn entries_of(txs: Seq<Seq<Entry>>) -> Seq<Entry>
    decreases txs.len(),
{
    if txs.len() == 0 {
        seq![]
    } else {
        entries_of(txs.drop_last()) + txs.last()
    }
}

/// The accounts entries touch, each once, in order of first use.
pub open spec fn distinct_accounts(es: Seq<Entry>) -> Seq<AccountId>
    decreases es.len(),
{
    if es.len() == 0 {
        seq![]
    } else {
        let d = distinct_accounts(es.drop_last());
        if d.contains(es.last().account) { d } else { d.push(es.last().account) }
    }
}

/// The accounts a sequence of transactions touches, each once.
pub open spec fn accounts(txs: Seq<Seq<Entry>>) -> Seq<AccountId> {
    distinct_accounts(entries_of(txs))
}

/// The sum of the balances of the given accounts.
pub open spec fn sum_balances(txs: Seq<Seq<Entry>>, accs: Seq<AccountId>) -> int
    decreases accs.len(),
{
    if accs.len() == 0 {
        0
    } else {
        sum_balances(txs, accs.drop_last()) + balance(txs, accs.last())
    }
}

/// The trial balance: every account's balance, summed (LEDGER-2).
pub open spec fn trial(txs: Seq<Seq<Entry>>) -> int {
    sum_balances(txs, accounts(txs))
}

/// The most entries a transaction, or a whole ledger, may hold (LEDGER-6). Within it, every
/// total fits a `u128` and every balance an `i128`.
pub const MAX_ENTRIES: u64 = 0x4000_0000_0000_0000;

/// Posting would take the ledger past [`MAX_ENTRIES`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LedgerFull;

/// An append-only list of transactions.
pub struct Ledger {
    transactions: Vec<Transaction>,
    entries: u64,
}

/// How many entries a sequence of transactions holds.
pub open spec fn count(txs: Seq<Seq<Entry>>) -> int
    decreases txs.len(),
{
    if txs.len() == 0 {
        0
    } else {
        count(txs.drop_last()) + txs.last().len()
    }
}

impl View for Ledger {
    type V = Seq<Seq<Entry>>;

    closed spec fn view(&self) -> Seq<Seq<Entry>> {
        self.transactions@.map_values(|t: Transaction| t@)
    }
}

impl Ledger {
    /// Every posted transaction is valid and the entry count is tracked and capped.
    pub closed spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self@.len() ==> valid(#[trigger] self@[i])
        &&& self.entries as int == count(self@)
        &&& self.entries <= MAX_ENTRIES
    }

    pub fn new() -> (r: Ledger)
        ensures
            r.wf(),
            r@ == Seq::<Seq<Entry>>::empty(),
    {
        let r = Ledger { transactions: Vec::new(), entries: 0 };
        assert(r@ =~= Seq::<Seq<Entry>>::empty());
        r
    }

    pub fn transactions(&self) -> (r: &[Transaction])
        ensures
            r@.map_values(|t: Transaction| t@) == self@,
    {
        self.transactions.as_slice()
    }

    pub fn balance(&self, account: AccountId) -> (r: i128)
        requires
            self.wf(),
        ensures
            r == balance(self@, account),
    {
        let mut s: i128 = 0;
        let mut i: usize = 0;
        proof {
            lemma_count_take(self@, self@.len() as int);
        }
        while i < self.transactions.len()
            invariant
                i <= self.transactions.len(),
                self.wf(),
                s as int == balance(self@.take(i as int), account),
                -(count(self@.take(i as int)) * (u64::MAX as int)) <= s as int <= count(self@.take(i as int)) * (u64::MAX as int),
            decreases self.transactions.len() - i,
        {
            let ghost txs = self@;
            let n = self.transactions[i].net(account);
            proof {
                assert(self.transactions@[i as int]@ == txs[i as int]);
                assert(txs.take(i as int + 1).drop_last() =~= txs.take(i as int));
                lemma_net_bound(txs[i as int], account);
                lemma_count_take(txs, i as int + 1);
                lemma_count_take(txs, txs.len() as int);
                lemma_count_le(txs, i as int + 1);
                assert(n as int == net(txs[i as int], account));
                assert(count(txs.take(i as int + 1)) <= MAX_ENTRIES);
                lemma_fits(count(txs.take(i as int + 1)));
            }
            s += n;
            i += 1;
        }
        assert(self@.take(self.transactions.len() as int) =~= self@);
        s
    }

    /// Always zero (LEDGER-2), so nothing needs computing.
    pub fn trial_balance(&self) -> (r: i128)
        requires
            self.wf(),
        ensures
            r == trial(self@),
    {
        proof {
            lemma_trial_balance_zero(self);
        }
        0
    }

    pub fn post(&mut self, t: Transaction) -> (r: Result<(), LedgerFull>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r is Err <==> count(old(self)@) + t@.len() > MAX_ENTRIES,
            r is Ok ==> final(self)@ == old(self)@.push(t@),
            r is Ok ==> final(self)@.take(old(self)@.len() as int) == old(self)@,
            r is Ok ==> forall|a: AccountId| #[trigger] balance(final(self)@, a) == balance(old(self)@, a) + net(t@, a),
            r is Err ==> final(self)@ == old(self)@,
    {
        proof {
            use_type_invariant(&t);
        }
        let n = t.entries().len();
        if n as u64 > MAX_ENTRIES - self.entries {
            return Err(LedgerFull);
        }
        let ghost before = self@;
        self.entries += n as u64;
        self.transactions.push(t);
        assert(self@ =~= before.push(t@));
        assert(self@.drop_last() =~= before);
        assert(self@.take(before.len() as int) =~= before);
        assert(forall|i: int| 0 <= i < self@.len() ==> valid(#[trigger] self@[i])) by {
            assert forall|i: int| 0 <= i < self@.len() implies valid(#[trigger] self@[i]) by {
                if i < before.len() {
                    assert(self@[i] == before[i]);
                }
            }
        }
        Ok(())
    }
}


/// LEDGER-5: every transaction touches at least two distinct accounts.
pub proof fn lemma_transaction_touches_two_accounts(tracked t: &Transaction)
    ensures
        touches_two_accounts(t@),
{
    use_type_invariant(t);
}

/// LEDGER-6: a ledger holds at most [`MAX_ENTRIES`] entries in total.
pub proof fn lemma_ledger_within_cap(l: &Ledger)
    requires
        l.wf(),
    ensures
        count(l@) <= MAX_ENTRIES,
{
}

/// LEDGER-2: the trial balance of every ledger is zero.
pub proof fn lemma_trial_balance_zero(l: &Ledger)
    requires
        l.wf(),
    ensures
        trial(l@) == 0,
{
    lemma_trial_zero(l@);
}

proof fn lemma_fits(c: int)
    requires
        0 <= c <= MAX_ENTRIES,
    ensures
        c * (u64::MAX as int) < i128::MAX,
{
    assert(c * (u64::MAX as int) <= (MAX_ENTRIES as int) * (u64::MAX as int)) by (nonlinear_arith)
        requires
            0 <= c <= MAX_ENTRIES,
    ;
    assert((MAX_ENTRIES as int) * (u64::MAX as int) < i128::MAX) by (compute_only);
}

proof fn lemma_count_take(txs: Seq<Seq<Entry>>, i: int)
    requires
        0 <= i <= txs.len(),
    ensures
        i > 0 ==> count(txs.take(i)) == count(txs.take(i - 1)) + txs[i - 1].len(),
        i == txs.len() ==> count(txs.take(i)) == count(txs),
{
    if i > 0 {
        assert(txs.take(i).drop_last() =~= txs.take(i - 1));
    }
    if i == txs.len() {
        assert(txs.take(i) =~= txs);
    }
}

proof fn lemma_count_le(txs: Seq<Seq<Entry>>, i: int)
    requires
        0 <= i <= txs.len(),
    ensures
        count(txs.take(i)) <= count(txs),
    decreases txs.len() - i,
{
    if i < txs.len() {
        lemma_count_le(txs, i + 1);
        lemma_count_take(txs, i + 1);
    } else {
        assert(txs.take(i) =~= txs);
    }
}

proof fn lemma_net_bound(es: Seq<Entry>, a: AccountId)
    ensures
        -(es.len() * (u64::MAX as int)) <= net(es, a) <= es.len() * (u64::MAX as int),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_net_bound(es.drop_last(), a);
    }
}

proof fn lemma_net_append(s1: Seq<Entry>, s2: Seq<Entry>, a: AccountId)
    ensures
        net(s1 + s2, a) == net(s1, a) + net(s2, a),
    decreases s2.len(),
{
    if s2.len() > 0 {
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        lemma_net_append(s1, s2.drop_last(), a);
    } else {
        assert(s1 + s2 =~= s1);
    }
}

proof fn lemma_balance_entries(txs: Seq<Seq<Entry>>, a: AccountId)
    ensures
        balance(txs, a) == net(entries_of(txs), a),
    decreases txs.len(),
{
    if txs.len() > 0 {
        lemma_balance_entries(txs.drop_last(), a);
        lemma_net_append(entries_of(txs.drop_last()), txs.last(), a);
    }
}

spec fn sum_nets(es: Seq<Entry>, accs: Seq<AccountId>) -> int
    decreases accs.len(),
{
    if accs.len() == 0 {
        0
    } else {
        sum_nets(es, accs.drop_last()) + net(es, accs.last())
    }
}

proof fn lemma_sum_balances_nets(txs: Seq<Seq<Entry>>, accs: Seq<AccountId>)
    ensures
        sum_balances(txs, accs) == sum_nets(entries_of(txs), accs),
    decreases accs.len(),
{
    if accs.len() > 0 {
        lemma_sum_balances_nets(txs, accs.drop_last());
        lemma_balance_entries(txs, accs.last());
    }
}

spec fn sum_signed(es: Seq<Entry>) -> int
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else {
        sum_signed(es.drop_last()) + signed(es.last())
    }
}

spec fn hit(accs: Seq<AccountId>, x: Entry) -> int
    decreases accs.len(),
{
    if accs.len() == 0 {
        0
    } else {
        hit(accs.drop_last(), x) + if accs.last() == x.account { signed(x) } else { 0 }
    }
}

proof fn lemma_sum_nets_empty(accs: Seq<AccountId>)
    ensures
        sum_nets(seq![], accs) == 0,
    decreases accs.len(),
{
    if accs.len() > 0 {
        lemma_sum_nets_empty(accs.drop_last());
    }
}

proof fn lemma_sum_nets_step(es: Seq<Entry>, accs: Seq<AccountId>)
    requires
        es.len() > 0,
    ensures
        sum_nets(es, accs) == sum_nets(es.drop_last(), accs) + hit(accs, es.last()),
    decreases accs.len(),
{
    if accs.len() > 0 {
        lemma_sum_nets_step(es, accs.drop_last());
    }
}

proof fn lemma_hit_zero(accs: Seq<AccountId>, x: Entry)
    requires
        !accs.contains(x.account),
    ensures
        hit(accs, x) == 0,
    decreases accs.len(),
{
    if accs.len() > 0 {
        assert(!accs.drop_last().contains(x.account)) by {
            if accs.drop_last().contains(x.account) {
                let j = choose|j: int| 0 <= j < accs.drop_last().len() && accs.drop_last()[j] == x.account;
                assert(accs[j] == x.account);
            }
        }
        assert(accs.last() == accs[accs.len() - 1]);
        lemma_hit_zero(accs.drop_last(), x);
    }
}

proof fn lemma_hit(accs: Seq<AccountId>, x: Entry)
    requires
        accs.no_duplicates(),
        accs.contains(x.account),
    ensures
        hit(accs, x) == signed(x),
    decreases accs.len(),
{
    let d = accs.drop_last();
    let k = choose|k: int| 0 <= k < accs.len() && accs[k] == x.account;
    if accs.last() == x.account {
        assert(!d.contains(x.account)) by {
            if d.contains(x.account) {
                let j = choose|j: int| 0 <= j < d.len() && d[j] == x.account;
                assert(accs[j] == accs[accs.len() - 1]);
            }
        }
        lemma_hit_zero(d, x);
    } else {
        assert(k < accs.len() - 1);
        assert(d[k] == x.account);
        assert(d.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < d.len() && 0 <= j < d.len() && i != j implies d[i] != d[j] by {
                assert(d[i] == accs[i] && d[j] == accs[j]);
            }
        }
        lemma_hit(d, x);
    }
}

proof fn lemma_interchange(es: Seq<Entry>, accs: Seq<AccountId>)
    requires
        accs.no_duplicates(),
        forall|i: int| 0 <= i < es.len() ==> accs.contains(#[trigger] es[i].account),
    ensures
        sum_nets(es, accs) == sum_signed(es),
    decreases es.len(),
{
    if es.len() == 0 {
        assert(es =~= seq![]);
        lemma_sum_nets_empty(accs);
    } else {
        lemma_sum_nets_step(es, accs);
        assert(accs.contains(es[es.len() - 1].account));
        lemma_hit(accs, es.last());
        let d = es.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies accs.contains(#[trigger] d[i].account) by {
            assert(d[i] == es[i]);
        }
        lemma_interchange(d, accs);
    }
}

proof fn lemma_distinct(es: Seq<Entry>)
    ensures
        distinct_accounts(es).no_duplicates(),
        forall|i: int| 0 <= i < es.len() ==> distinct_accounts(es).contains(#[trigger] es[i].account),
    decreases es.len(),
{
    if es.len() > 0 {
        let d = es.drop_last();
        lemma_distinct(d);
        let da = distinct_accounts(d);
        let x = es.last().account;
        if !da.contains(x) {
            let p = da.push(x);
            assert(p.no_duplicates()) by {
                assert forall|i: int, j: int| 0 <= i < p.len() && 0 <= j < p.len() && i != j implies p[i] != p[j] by {
                    if i == da.len() {
                        assert(p[j] == da[j]);
                    } else if j == da.len() {
                        assert(p[i] == da[i]);
                    } else {
                        assert(p[i] == da[i] && p[j] == da[j]);
                    }
                }
            }
            assert forall|i: int| 0 <= i < es.len() implies p.contains(#[trigger] es[i].account) by {
                if i < d.len() {
                    assert(d[i] == es[i]);
                    let k = choose|k: int| 0 <= k < da.len() && da[k] == d[i].account;
                    assert(p[k] == da[k]);
                } else {
                    assert(p[da.len() as int] == x);
                }
            }
        } else {
            assert forall|i: int| 0 <= i < es.len() implies da.contains(#[trigger] es[i].account) by {
                if i < d.len() {
                    assert(d[i] == es[i]);
                }
            }
        }
    }
}

proof fn lemma_signed_total(es: Seq<Entry>)
    ensures
        sum_signed(es) == total(es, Side::Debit) - total(es, Side::Credit),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_signed_total(es.drop_last());
    }
}

proof fn lemma_signed_append(s1: Seq<Entry>, s2: Seq<Entry>)
    ensures
        sum_signed(s1 + s2) == sum_signed(s1) + sum_signed(s2),
    decreases s2.len(),
{
    if s2.len() > 0 {
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        lemma_signed_append(s1, s2.drop_last());
    } else {
        assert(s1 + s2 =~= s1);
    }
}

proof fn lemma_entries_zero(txs: Seq<Seq<Entry>>)
    requires
        forall|i: int| 0 <= i < txs.len() ==> valid(#[trigger] txs[i]),
    ensures
        sum_signed(entries_of(txs)) == 0,
    decreases txs.len(),
{
    if txs.len() > 0 {
        let d = txs.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies valid(#[trigger] d[i]) by {
            assert(d[i] == txs[i]);
        }
        lemma_entries_zero(d);
        assert(valid(txs[txs.len() - 1]));
        lemma_signed_total(txs.last());
        lemma_signed_append(entries_of(d), txs.last());
    }
}

proof fn lemma_trial_zero(txs: Seq<Seq<Entry>>)
    requires
        forall|i: int| 0 <= i < txs.len() ==> valid(#[trigger] txs[i]),
    ensures
        trial(txs) == 0,
{
    let es = entries_of(txs);
    let accs = accounts(txs);
    lemma_sum_balances_nets(txs, accs);
    lemma_distinct(es);
    lemma_interchange(es, accs);
    lemma_entries_zero(txs);
}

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

impl Default for Ledger {
    fn default() -> Self {
        Self::new()
    }
}

impl Ledger {
    /// Every account any transaction touches. Not verified: no axiom depends on it.
    pub fn accounts(&self) -> BTreeSet<AccountId> {
        self.transactions()
            .iter()
            .flat_map(|t| t.entries().iter().map(|e| e.account))
            .collect()
    }
}
