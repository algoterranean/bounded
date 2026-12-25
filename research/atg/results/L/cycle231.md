# L231 · Coded incompatible products by descending rank

Cycle 231, L for PI and X. Proposed paper theorem. T = universal PV₁, H = L₂; Dec and CC are as in [L92](cycle92.md), [L108a](cycle108.md). Use all full marked [native v1](../Z/cycle32.md) rows, both hidden work origins, arbitrary positive questions, arbitrary verifying outputs, and the inclusive square Q(n)=(n+2)². No native changes. The only procedures here are external bounded gate queries and proof writers. **No P ≠ NP implication is established.**

## L231a · Polynomial-size supply, represented clique demand

Suppose M is a T-model with a perfect table e, satisfying L108a's total bounded-domain collection CC. Let F be an undecided formula. For each **represented unary k≥2 and fixed standard integer t≥2**, there is one coded list of

    N = 1 + (k−1)t(t−1)/2

distinct equal-depth undecided prefix restrictions of F, for which one of the following occurs:

1. One coded list of k products of restrictions from this list, each using the same number r (1≤r<t) of distinct restrictions on separate assignment fields, all individually EF-unrefuted in M. The products may be taken on pairwise disjoint sets of original indices. There is a single coded array of EF incompatibility proofs for every pair of distinct products.
2. Some cofinal T-extension of M simultaneously solves t different prefix classes from the original list.

The first outcome requires actual EF-unrefutability in M, not survival at a chosen price; the pair exclusion proofs are internal, even when k is nonstandard. The second uses separate fields, so the t solutions of F are different. Refuting both outcomes at the displayed hypotheses would disprove the theorem.

**Proof.** Use [L226b](cycle226.md) with demand N; let A_i be the resulting individually EF-unrefuted restrictions with distinct prefixes at one common depth. Write A[S] for their conjunction on disjoint assignment fields indexed by a finite set S, with canonical sorted encoding, no field identifications. If some t-index product is EF-unrefuted, apply Oliveira's extension lemma once to it and take the hull of M and the t represented-length witnesses, giving outcome 2.

Otherwise every t-subset has an actual EF refutation in M. The subset codes have a common old bit-width bound, and the relation “invalid code, or supplied EF refutation of the coded product” is total on that bounded domain. CC gives a represented unary bound B on these refutations (the circuit width pays for the bound). Initially the pool is all N indices.

For each r=t−1,t−2,…,1 maintain a coded remaining pool I and a represented B such that every (r+1)-subset of I has an EF refutation through B. The sequence of stages here is standard finite; we will not require a coded sequence of unbounded collection applications. For any two disjoint r-subsets S,T of I, their union has 2r≥r+1 distinct indices. Project to a canonical (r+1)-subset. A supplied refutation through B gives, by supplied-valuation soundness and the L92a guarded writer, a verified refutation of A[S]∧A[T] (on separate fields). There is an explicit fixed-polynomial output bound C in the charged size of the original list, r, B and the compiler data, uniform over these S,T. Need not know the bound relative to F alone. Proofs of size ≤C for such pairs can be found using the L99a bounded solver with parameter e to search the bounded checked proof gate. Thus a k-list of pairwise disjoint r-subsets from I can supply a coded pair-proof array through C by an explicit pair scan. Its cost is polynomial in supplied lengths including unary k and C.

Assume outcome 1 is unavailable. Consider all padded candidate codes consisting of k pairwise disjoint r-subsets of I and their full verified array of incompatibility proofs through C. All such codes have a common **represented** width: the array pays O(k²(C+1)) bits plus the explicit index fields and delimiters. A code either fails the open checks or at least one product in it has an EF refutation of some represented length, since otherwise it would be outcome 1. The open relation that returns a malformation flag on a bad code, or a product index and an actual checked refutation on a legal code, is total over that bounded domain. Apply CC to it. This gives one common represented unary D bounding one such individual proof in **every legal candidate code**, without enlarging the previously fixed pair-proof bound C.

Start an empty selection. Search in the remaining pool for an r-subset S such that A[S] has no checked EF refutation through D. This is a fixed bounded PV formula, decided (and existentially witnessed) by the SAT solver in the perfect-table model, as in L99a. If none exists stop. Otherwise remove its r indices from the remaining pool and append S to the selection. Iterate for at most k steps, with unary k and explicit arrays; all queries, checks and counters have polynomial charged lengths. Full bounded induction in the perfect model verifies the loop. If k are selected, the pair scan from the **original** stage pool I writes the required proofs within C. All selected products lack refutations through D, contrary to the total-collection bound on the resulting legal candidate. Hence the loop stops with at most k−1 selections. The leftover pool loses at most r(k−1) indices and all its r-subsets have refutations through D. This supplies the next invariant, with bound D.

At the end of the r=1 stage at least

    N − (k−1) Σ_{r=1}^{t−1} r = 1

old indices remain, but their singleton products now have actual refutations. This contradicts the initial unrefutability. Thus if outcome 2 fails, outcome 1 exists. All pair proof bounds are obtained before the corresponding application of total collection; no self-referential choice of bounds is made. Each CC relation is total even on malformed candidates, and no use is made of collection on a partial refutation predicate.

**Useful corollary.** If in such M there is a standard k₀ ruling out every family of k₀ pairwise incompatible EF-unrefuted gates, then for each fixed standard t there is a cofinal extension supplying t distinct solutions of F. Compactness applied to the open diagram of M plus countably many distinct bounded-width names satisfying F gives one cofinal T-extension with infinitely many distinct solutions (externally). Every finite part is realized by the preceding family, and each new name is bounded by an old all-ones word. In particular any fixed standard cap on the externally realizable solution count forces arbitrarily large internally coded families of incompatible tests. This is not a theorem of the required incompatibility or finite solution cap under P ≠ NP.

## Comparison and limits

[L226c](cycle226.md) proves a finite merger alternative for standard k,t, with k^ceil(log₂ t) initial prefixes. L231a instead uses a polynomial initial count, allows **represented** unary clique demand k, and returns one internal array of proofs, but still uses standard-finite descending rank t. It does not give a uniform fixed polynomial bound on the proof prices across stages, nor an internal loop for arbitrary nonstandard t. The parent repository [§608](../../../doc/plan/tensor_pv1/608_BRANCHES.md) assumes a maximum standard finite incompatible family and studies supports/amalgamation; [§611](../../../doc/plan/tensor_pv1/611_MANY_INTERVALS.md) assumes verified shortening and obtains incompatible first-position intervals. [§612](../../../doc/plan/tensor_pv1/612_SAME_LIST.md) has separately bounded proof-price cases and constructs common targets; [§701](../../../doc/plan/tensor_pv1/701_PRICE_STABILITY.md) distinguishes external infinite families from coded families. Unlike those constructions this descending selection is performed in one CC perfect model with no shortening premise. No priority claim. In particular this does **not** construct a perfect table or a model with ¬Dec; it constrains any allowed omission model of L226b. For a route using P ≠ NP, it is still necessary to construct such a model or contradict all possible realizations of a T-verified selector. Next test: use an efficiently checkable certificate of a bounded rank cap on simultaneous solutions (rather than a proof-price assumption) and ask whether this can force a true contradiction in the original logical case. Neither the code nor an EF incompatibility proof supplies a known uniform bound on the actual witness lengths in P ≠ NP seed hulls.

## Finite control

The following combinatorial control treats liveness as membership in a downward-closed family represented by facets. It checks the count and descending rank argument only, not CC, native gates, or EF writers. In a real model bounded-price survival is not assumed equal to unrefutability; the two-step collection argument above is essential.

```python
from itertools import combinations
from random import Random
rng=Random(231)
trials=0
for t in range(2,5):
  for k in range(2,5):
    N=1+(k-1)*t*(t-1)//2
    for _ in range(100):
      facets=[frozenset({i}) for i in range(N)]
      facets += [frozenset(rng.sample(range(N), rng.randrange(1,t)))
                 for __ in range(3*N)]
      live=lambda S:any(S<=F for F in facets)
      I=set(range(N))
      got=False
      for r in range(t-1,0,-1):
        assert not any(live(frozenset(S)) for S in combinations(I,r+1))
        selected=[]
        while len(selected)<k:
          S=next((frozenset(S) for S in combinations(I,r)
                  if live(frozenset(S))),None)
          if S is None: break
          selected.append(S)
          I-=S
        if len(selected)==k:
          assert all(not live(S|T) for S,T in combinations(selected,2))
          got=True
          break
        assert all(len(S)==r for S in selected)
      assert got
      trials+=1
print("L231",trials)
```

