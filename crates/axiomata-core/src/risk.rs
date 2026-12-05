//! Which failing axioms put an axiom at risk (CORE-4), stated and proven with Verus over a
//! dependency graph whose axioms are numbered `0..n`.

use vstd::prelude::*;

verus! {

/// Whether axiom `u` depends directly on axiom `v`. Dependencies outside `0..n` are no edge.
pub open spec fn edge(deps: Seq<Vec<usize>>, u: int, v: int) -> bool {
    0 <= u < deps.len() && 0 <= v < deps.len() && deps[u]@.contains(v as usize)
}

/// Whether `p` follows dependencies, one edge at a time, through at least one edge.
pub open spec fn is_path(deps: Seq<Vec<usize>>, p: Seq<int>) -> bool {
    &&& p.len() >= 2
    &&& forall|i: int| 0 <= i < p.len() - 1 ==> #[trigger] edge(deps, p[i], p[i + 1])
}

/// Whether `b` is in `deps⁺(a)`: reachable from `a` through one or more dependencies.
pub open spec fn reaches(deps: Seq<Vec<usize>>, a: int, b: int) -> bool {
    exists|p: Seq<int>| #[trigger] is_path(deps, p) && p[0] == a && p.last() == b
}

/// How many of `seen` are still false.
pub open spec fn unseen(seen: Seq<bool>) -> nat
    decreases seen.len(),
{
    if seen.len() == 0 {
        0
    } else {
        unseen(seen.drop_last()) + if seen.last() {
            0nat
        } else {
            1nat
        }
    }
}

proof fn lemma_unseen_mark(seen: Seq<bool>, i: int)
    requires
        0 <= i < seen.len(),
        !seen[i],
    ensures
        unseen(seen.update(i, true)) + 1 == unseen(seen),
    decreases seen.len(),
{
    let after = seen.update(i, true);
    if i == seen.len() - 1 {
        assert(after.drop_last() =~= seen.drop_last());
    } else {
        assert(after.drop_last() =~= seen.drop_last().update(i, true));
        lemma_unseen_mark(seen.drop_last(), i);
    }
}

/// A path from `a`, extended by one more edge, is a path from `a`.
proof fn lemma_extend(deps: Seq<Vec<usize>>, a: int, u: int, v: int)
    requires
        u == a || reaches(deps, a, u),
        edge(deps, u, v),
    ensures
        reaches(deps, a, v),
{
    if u == a {
        let p = seq![a, v];
        assert(is_path(deps, p)) by {
            assert forall|i: int| 0 <= i < p.len() - 1 implies #[trigger] edge(
                deps,
                p[i],
                p[i + 1],
            ) by {
                assert(i == 0);
            }
        }
        assert(p.last() == v);
    } else {
        let p = choose|p: Seq<int>| #[trigger] is_path(deps, p) && p[0] == a && p.last() == u;
        let q = p.push(v);
        assert(is_path(deps, q)) by {
            assert forall|i: int| 0 <= i < q.len() - 1 implies #[trigger] edge(
                deps,
                q[i],
                q[i + 1],
            ) by {
                if i < p.len() - 1 {
                    assert(q[i] == p[i] && q[i + 1] == p[i + 1]);
                    assert(edge(deps, p[i], p[i + 1]));
                } else {
                    assert(q[i] == u && q[i + 1] == v);
                }
            }
        }
        assert(q[0] == a && q.last() == v);
    }
}

/// A set that holds every direct dependency of `a` and is closed under dependencies holds
/// everything `a` reaches.
proof fn lemma_closed_holds_reached(deps: Seq<Vec<usize>>, seen: Seq<bool>, a: int, p: Seq<int>)
    requires
        seen.len() == deps.len(),
        forall|v: int| #[trigger] edge(deps, a, v) ==> seen[v],
        forall|u: int, v: int| #[trigger] edge(deps, u, v) && seen[u] ==> seen[v],
        is_path(deps, p),
        p[0] == a,
    ensures
        seen[p.last()],
    decreases p.len(),
{
    let last = p.len() - 2;
    assert(edge(deps, p[last], p[last + 1]));
    if p.len() == 2 {
        assert(edge(deps, a, p[1]));
    } else {
        let q = p.drop_last();
        assert(is_path(deps, q)) by {
            assert forall|i: int| 0 <= i < q.len() - 1 implies #[trigger] edge(
                deps,
                q[i],
                q[i + 1],
            ) by {
                assert(edge(deps, p[i], p[i + 1]));
            }
        }
        lemma_closed_holds_reached(deps, seen, a, q);
        assert(seen[q.last()]);
        assert(q.last() == p[p.len() - 2]);
    }
}

/// Marks every unseen direct dependency of `u` and pushes it onto `stack`.
fn mark_children(
    deps: &[Vec<usize>],
    Ghost(a): Ghost<usize>,
    u: usize,
    seen: &mut Vec<bool>,
    stack: &mut Vec<usize>,
)
    requires
        u < deps.len(),
        a < deps.len(),
        old(seen).len() == deps.len(),
        u == a || reaches(deps@, a as int, u as int),
    ensures
        final(seen).len() == deps.len(),
        forall|x: int| 0 <= x < final(seen).len() && old(seen)[x] ==> #[trigger] final(seen)[x],
        forall|x: int|
            0 <= x < final(seen).len() && #[trigger] final(seen)[x] && !old(seen)[x] ==> reaches(
                deps@,
                a as int,
                x,
            ) && final(stack)@.contains(x as usize),
        forall|v: int| #[trigger] edge(deps@, u as int, v) ==> final(seen)[v],
        final(stack).len() >= old(stack).len(),
        final(stack)@.take(old(stack).len() as int) == old(stack)@,
        forall|i: int|
            old(stack).len() <= i < final(stack).len() ==> #[trigger] final(stack)@[i] < deps.len() && final(seen)[final(stack)@[i] as int] && !old(seen)[final(stack)@[i] as int],
        unseen(final(seen)@) + final(stack).len() == unseen(old(seen)@) + old(stack).len(),
{
    let n = deps.len();
    let children = &deps[u];
    let mut j: usize = 0;
    while j < children.len()
        invariant
            n == deps.len(),
            u < n,
            a < n,
            children@ == deps@[u as int]@,
            j <= children.len(),
            seen.len() == n,
            u == a || reaches(deps@, a as int, u as int),
            forall|x: int| 0 <= x < seen.len() && old(seen)[x] ==> #[trigger] seen[x],
            forall|x: int|
                0 <= x < seen.len() && #[trigger] seen[x] && !old(seen)[x] ==> reaches(
                    deps@,
                    a as int,
                    x,
                ) && stack@.contains(x as usize),
            forall|k: int| 0 <= k < j && #[trigger] children@[k] < n ==> seen[children@[k] as int],
            stack.len() >= old(stack).len(),
            stack@.take(old(stack).len() as int) == old(stack)@,
            forall|i: int|
                old(stack).len() <= i < stack.len() ==> #[trigger] stack@[i] < n && seen[stack@[i] as int] && !old(seen)[stack@[i] as int],
            unseen(seen@) + stack.len() == unseen(old(seen)@) + old(stack).len(),
        decreases children.len() - j,
    {
        let v = children[j];
        if v < n && !seen[v] {
            proof {
                assert(edge(deps@, u as int, v as int));
                lemma_extend(deps@, a as int, u as int, v as int);
                lemma_unseen_mark(seen@, v as int);
            }
            let ghost before = stack@;
            seen.set(v, true);
            stack.push(v);
            proof {
                assert(stack@.take(old(stack).len() as int) =~= before.take(
                    old(stack).len() as int,
                ));
                assert(stack@[stack.len() - 1] == v);
                assert forall|x: int|
                    0 <= x < seen.len() && #[trigger] seen[x] && !old(seen)[x] implies reaches(
                    deps@,
                    a as int,
                    x,
                ) && stack@.contains(x as usize) by {
                    if x != v as int {
                        let k = choose|k: int| 0 <= k < before.len() && before[k] == x as usize;
                        assert(stack@[k] == before[k]);
                    } else {
                        assert(stack@[stack.len() - 1] == v);
                    }
                }
                assert forall|i: int|
                    old(stack).len() <= i < stack.len() implies #[trigger] stack@[i] < n
                    && seen[stack@[i] as int] && !old(seen)[stack@[i] as int] by {
                    if i < before.len() {
                        assert(stack@[i] == before[i]);
                    }
                }
            }
        }
        j += 1;
    }
    proof {
        assert forall|v: int| #[trigger] edge(deps@, u as int, v) implies seen[v] by {
            let k = choose|k: int| 0 <= k < children@.len() && children@[k] == v as usize;
            assert(children@[k] < n);
        }
    }
}

/// Which axioms put axiom `a` at risk (CORE-4): `r[b]` holds exactly when `b` is failing and
/// reachable from `a` through its dependencies. `deps[u]` lists the axioms `u` depends on
/// directly; entries outside `0..n` are ignored.
// NOTE: the loop pops in its body, not in `while let`, so its invariant can name the stack
// before the pop.
#[allow(clippy::manual_while_let_some)]
pub fn at_risk(deps: &[Vec<usize>], failing: &[bool], a: usize) -> (r: Vec<bool>)
    requires
        a < deps.len(),
        failing.len() == deps.len(),
    ensures
        r.len() == deps.len(),
        forall|b: int|
            0 <= b < deps.len() ==> (#[trigger] r[b] <==> reaches(deps@, a as int, b)
                && failing[b]),
{
    let n = deps.len();
    let mut seen: Vec<bool> = Vec::new();
    while seen.len() < n
        invariant
            seen.len() <= n,
            forall|x: int| 0 <= x < seen.len() ==> !#[trigger] seen[x],
        decreases n - seen.len(),
    {
        seen.push(false);
    }
    let mut stack: Vec<usize> = Vec::new();
    mark_children(deps, Ghost(a), a, &mut seen, &mut stack);
    while !stack.is_empty()
        invariant
            n == deps.len(),
            a < n,
            seen.len() == n,
            forall|x: int| 0 <= x < n && #[trigger] seen[x] ==> reaches(deps@, a as int, x),
            forall|i: int|
                0 <= i < stack.len() ==> #[trigger] stack@[i] < n && seen[stack@[i] as int],
            forall|v: int| #[trigger] edge(deps@, a as int, v) ==> seen[v],
            forall|x: int, v: int|
                #[trigger] edge(deps@, x, v) && seen[x] && !stack@.contains(x as usize)
                    ==> seen[v],
        decreases unseen(seen@) + stack.len(),
    {
        let ghost head = stack@;
        let x = stack.pop().unwrap();
        let ghost popped = stack@;
        proof {
            assert(head == popped.push(x));
        }
        let ghost seen_before = seen@;
        proof {
            assert(x < n);
        }
        mark_children(deps, Ghost(a), x, &mut seen, &mut stack);
        proof {
            assert(stack@.take(popped.len() as int) == popped);
            assert forall|i: int| 0 <= i < stack.len() implies #[trigger] stack@[i] < n
                && seen[stack@[i] as int] by {
                if i < popped.len() {
                    assert(stack@[i] == stack@.take(popped.len() as int)[i]);
                }
            }
            assert forall|y: int, v: int|
                #[trigger] edge(deps@, y, v) && seen[y] && !stack@.contains(y as usize)
                    implies seen[v] by {
                if y != x as int {
                    if seen_before[y] {
                        if popped.contains(y as usize) {
                            let k = choose|k: int| 0 <= k < popped.len() && popped[k] == y as usize;
                            assert(stack@[k] == stack@.take(popped.len() as int)[k]);
                        }
                        assert(!head.contains(y as usize)) by {
                            if head.contains(y as usize) {
                                let k = choose|k: int| 0 <= k < head.len() && head[k] == y as usize;
                                if k < popped.len() {
                                    assert(head[k] == popped[k]);
                                    assert(popped.contains(y as usize));
                                }
                            }
                        }
                        assert(seen_before[v]);
                    } else {
                        assert(stack@.contains(y as usize));
                    }
                }
            }
        }
    }
    proof {
        assert forall|u: int, v: int| #[trigger] edge(deps@, u, v) && seen[u] implies seen[v] by {
            assert(!stack@.contains(u as usize));
        }
    }
    let mut r: Vec<bool> = Vec::new();
    let mut b: usize = 0;
    while b < n
        invariant
            n == deps.len(),
            failing.len() == n,
            seen.len() == n,
            b <= n,
            r.len() == b,
            forall|x: int| 0 <= x < n && #[trigger] seen[x] ==> reaches(deps@, a as int, x),
            forall|v: int| #[trigger] edge(deps@, a as int, v) ==> seen[v],
            forall|u: int, v: int| #[trigger] edge(deps@, u, v) && seen[u] ==> seen[v],
            forall|x: int|
                0 <= x < b ==> (#[trigger] r[x] <==> reaches(deps@, a as int, x) && failing[x]),
        decreases n - b,
    {
        proof {
            if reaches(deps@, a as int, b as int) {
                let p = choose|p: Seq<int>|
                    #[trigger] is_path(deps@, p) && p[0] == a as int && p.last() == b as int;
                lemma_closed_holds_reached(deps@, seen@, a as int, p);
            }
        }
        r.push(seen[b] && failing[b]);
        b += 1;
    }
    r
}

}
