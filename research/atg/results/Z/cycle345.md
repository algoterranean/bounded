# Z345 · Lean-checked tagged-survivor and distinct-path decoder invariant

Cycle 345. [E316](../E/cycle316.md), [Z337](cycle337.md). The finite cardinality and fresh-path iteration at the center of E316's simultaneous switching counting argument are now checked in Lean 4.26.0, using only Std: [SurvivorDecoder.lean](../../proofs/SurvivorDecoder.lean).

## Model and statements

Fix the initial full graph G, the canonical list of selected independent tagged terms, numbered by distinct natural IDs, and the retained edge set T'. For any full path p, assign an owner ID if its nonretained edges in the selected terms belong to a unique tagged witness; choose an arbitrary owner if there are none. Define `need w p` to mean that tagged term w contains at least one edge on p outside T' and outside the fixed restriction. The E316 partial-path completion and independence conditions imply:

* **Ownership:** if w is selected and `need w p`, then `owner p = w`. This is the premise `howner`, not a geometric fact proved here.
* **Current edges:** an edge e of G has not been deleted after recovering the list of path IDs R precisely when it is retained or its full path ID is not in R. Fixed edges never lie on recovered free paths. A selected term needing no deleted path is therefore still present.
* **Advice selection:** given any tagged witness still present, the decoder can name its unresolved child and take the first contained term of that child in fixed term order. Because the child is not already constantly one under the restriction and T', this term has an edge outside the restriction and T'. Its original full path is free, and that edge is in the current graph. This is the premise `selectEdge`. It need not select the originally tagged term, which is important for the E316 decoding method.

Define a *conservative* survivor list by erasing one owner ID at each recovered path, even when that path owns no tagged term. This potentially discards extra terms but never retains a term that was actually destroyed. The check is insensitive to the order of path deletions in the graph; the survivor list processes them sequentially. The assumption of distinct selected witness IDs matters: erasing one ID removes at most one selected term and leaves no duplicate occurrence.

The Lean theorems prove:

1. `survivorBound`: for every finite initially selected list W and every recovered list R, the length of W is at most the length of its conservative survivor list plus the length of R.
2. `survivorMem`: when W has distinct IDs, w survives precisely when w was initially selected and w is not the owner of any member of R.
3. `existsSurviving`: under ownership, if |R| < |W|, some initially selected tagged term needs none of the recovered paths. This is the surviving-term argument without any union over child subsets.
4. `decoderStep`: given advice selection, a surviving tagged term yields an unretained edge of the current graph whose original full path is free and not in R.
5. `decoderRun`: for any distinct, initially free prefix R and k satisfying |R|+k ≤ |W|, there exists an extension containing |R|+k distinct free paths, including every prefix path.
6. `recoverDistinctFreePaths`: in particular, starting at the empty prefix yields |W| distinct free paths.

The last theorem is the exact cardinality conclusion used in the E316 converse count before charging the per-stage child index, edge index and T' layer-position advice. It is existential: it does not formalize canonical advice strings, deterministic decoding, or the corresponding counting/injection of restrictions.

## Verification

```sh
lean --version
lean proofs/SurvivorDecoder.lean
```

Observed with Lean 4.26.0 (commit d8204c9fd894f91bbb2cdfec5912ec8196fd8562), exit 0:

```
'ATGSurvivorDecoder.recoverDistinctFreePaths' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

All proofs are kernel-checked; no sorry or custom axioms. For integration add `SurvivorDecoder` alongside the existing Lean checks. The formalization can be combined with Z337's terminal adversary as two separately verified finite ingredients; neither is a Lean certificate of the entire E316 switching theorem. The completion geometry, canonical encoding and advice count, probability estimates and circuit-depth induction, native table compiler and foundational proof bridges remain separate paper-proof obligations. The Std metatheory and unbounded finite-list formalization here are not themselves a bounded-arithmetic formalization. No stronger hierarchy endpoint or independence result follows from this formalization alone.
