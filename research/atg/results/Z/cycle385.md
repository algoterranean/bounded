# Z385 — E373 active-rank coding and exact moment incidence averaging (Lean)

**Status: checked finite combinatorics, with the graph-specific injection,
path extension lower bound, and regular incidence conditions explicit.**
This composes prior Z361/Z369/Z377 results and verifies E373's transition
from physical fan-in to the activity moment.

Let b(G) count active child labels on a complete graph G, and e(G) count bad restrictions it encodes. Let D be the per-step non-child advice charge, H=binom(N−s,ℓ−s), and s the number of recovered distinct free paths. The local decoding hypothesis is an actual injection

    Fin(e(G)) → Fin(D^s H) × RankWord(b(G),s).

A rank word is recursively s choices in the local active set. wordCode constructs a mixed-radix injection into Fin(b(G)^s), and reveal_complete proves that every sequence of active child labels is represented by such a rank word using each occurrence's index in the active list. No efficient enumeration is assumed; repetitions are allowed. In particular b(G)=0 and s>0 force e(G)=0. The local_active_capacity theorem applies Z361 finite pigeonhole to derive, rather than assume,

    e(G) ≤ D^s H b(G)^s.

The main composed theorem switching_moment_from_paths takes a finite enumeration of graphs of length G₀ (equal weight) and a list of actual restriction encoding multiplicities of length B (one per bad restriction). Put M=Σ_G b(G)^s, R=#restrictions, F=(ℓ!)^k. Assume Z369's local path-product hypotheses (possibly different p,u per restriction, u≤rs), equality of both incidence totals, regularity G₀ binom(N,ℓ)=RF, and the local rank-word injection. Then it proves the division-free inequality

    B G₀ N^s ≤ 2 R (D ℓ^(r+1))^s M.

For positive denominators this reads B/R≤2(D ℓ^(r+1)/N)^s E_G[b(G)^s]. For s≥1, absorbing 2 in the per-step constant and setting D=C₀r(2k)^r yields E373's raw-moment scaling. The proof applies Z369 integer half-completion and scaled sum, the pointwise injective capacity, finite summation, Z377 binomial ratio, and positive factorial/binomial cancellation. No moments, rational division, or analytic inequalities are axiomatized.

The independent moment_tail theorem proves M≤(#ordinary) B₀^s+(#exceptional) J^s when activity is bounded by B₀ and J on the respective lists. Roots and the final analytic inequality are not formalized.

Still not proved: that actual E373 graph encodings supply the local
injection, the actual graph/path extension and full incidence
bijections, uniform bounded-arithmetic implementation, or the arbitrary
gate circuit lower bound itself. The rank representation explains the
active-label charge; it does not establish the switching decoder's
graph-theoretic existence.

Checked Lean 4.26.0, Std, with previous proof imports:
```sh
mkdir -p /tmp/atg-lean385
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
for name in EncodingCount CompletionMultiplicity BinomialRatio; do
  "$L" -o "/tmp/atg-lean385/$name.olean" "research/atg/proofs/$name.lean"
done
LEAN_PATH=/tmp/atg-lean385 "$L" research/atg/proofs/ActivityMoment.lean
```
Exit 0. `switching_moment_from_paths` and `switching_moment` depend
on `[propext, Classical.choice, Quot.sound]`; `reveal_complete`
depends only on `[propext]`. No sorry or custom axioms.
