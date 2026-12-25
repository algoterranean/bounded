# L108 · Total collection and the exact-clock obstruction

Cycle 108, L, proposed for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md) programs. Any verifying answer including the last update Q(n)=(n+2)². T is universal PV₁, E=T+Dec, U=T+¬Dec and B=T₂(PV). Work with [L99a](cycle99.md)'s Batch counting different raw positive words. Write V for the theory of all standardly true universal closures of bounded PV formulas. Both V and the bounded formulas here use **number bounds by terms**, with an unbounded outer universal block permitted in V. V differs from the theory of true open universal formulas.

## L108a · A stronger theory gives exactly the same proof tests

Let CC be the following first-order scheme, one axiom for each fixed bounded PV predicate R with arbitrary parameters p.

    If ∀x≤a ∃y R(x,y,p)
    then some represented output width and one represented Boolean circuit
    supply such a y on every x≤a.

Use ordinary fixed bit widths for x and y, ignoring leading zeros, and explicit gate lists. Thus the circuit works simultaneously on possibly exponentially many inputs. Add also the following clause for open PV predicates. If Dec holds, some such circuit has an EF proof of the negation of the explicit gate assertion that a supplied x≤a violates R on its output. No fixed bound relative to a is imposed on the circuit, witness or proof size.

For H either L₂ or Batch:

* For S equal to T, E or U, even with arbitrary added existential-universal bounded premises as in [X102c](../X/cycle102.md), S proves H iff S+B+CC proves H.
* V+B+CC proves H iff its matching ordinary polynomial bound holds (PB for L₂, Many for Batch).

A discrepancy in either direction would refute this comparison. In particular replacing a single-witness proof by one allowed to collect arbitrary **total** relations over bounded domains, even by circuits, cannot close the difference between the single and batch targets. This result uses no SAT machine speedup, modified deadline or separation hypothesis.

**Model construction.** Let M be any T-model omitting one batch at e,k, with k=1 in the L₂ case. Take an elementary extension N realizing every finitely satisfiable one-variable type of cardinality at most |M| over at most |M| parameters. This standard saturation step follows by realizing all such types over each stage by compactness with its elementary diagram, and taking a union of an elementary chain of cofinality greater than |M|. In N take C consisting of all strings of length bounded by an M length. It contains M, is PV-closed by polynomial bounds, and is initial as a number cut. Thus bounded truth in C agrees with N, and on M parameters with M. Omission of the original tuple descends from N. B holds by L99a. Any added premises persist with the old leading witnesses.

As in [X102b](../X/cycle102.md), C has Dec exactly when M does. An undecided formula of M persists by elementarity and restriction. Conversely Dec in M implies that every cofinal T-extension of C still omits the tuple. Any new one would fit under an old bound and violate the old EF exclusion for that bounded search. [X100d](../X/cycle100.md) therefore gives Dec in C. For V all standardly true universal bounded statements descend by initiality.

**Total collection.** Suppose the CC antecedent holds in C, possibly on new parameters. Unless one M length H bounds witnesses for every x≤a, the type

    x≤a,    ∀y of length ≤H ¬R(x,y,p)    for all H from M

is finitely satisfiable in N. Write the length tests by bounded quantification using old all-ones strings, including width zero. The type has size at most |M|. A realization belongs to C by initiality and contradicts the antecedent. Thus there is a common H.

L99a's parameterized SAT solver eliminates bounded formulas by inside-out search and complement in C. Apply this to find y through H. For fixed R all code sizes, work, storage and circuit unrolling cost are polynomial in |e|+k+H+|a|+|p|+2. Fix those parameters and leave x as input bits. Use one bit for width zero if necessary. For open R, Dec on the explicit circuit-violation gates supplies the EF proof since no valuation can satisfy them. Here the polynomial unrolling need only implement the parameterized bounded solver, whose correctness is guaranteed inside C. No resource estimate is claimed for finding H or its proof. This proves the S comparison by completeness, using any countermodel for H as M.

For V a fixed polynomial bound is itself universal bounded by coding the list in a fixed polynomial bit length. Conversely if the bound fails, in an elementary extension of standard arithmetic choose e,k with no requested tuple through (|e|+k+2)^d for every standard d by compactness. Restrict to lengths through some such power. This gives M satisfying V and omitting the tuple, since every represented candidate has some such bound. Apply the construction. These are external proof comparisons. The V direction for a single miss uses the familiar bounded truth argument, with CC added.

## L108b · Exact failure of partial uniformization

If PB holds but Many fails, there exists a V+B+CC model with one e,k omitting Batch and one **open** PV relation F(j,h) with parameters e,k, j≤k, that is single valued, has a proper successor-closed initial segment as domain, and whose values are cofinal in the represented lengths (h is encoded by a unary word). For all represented lengths b≥|e|+k+2 its rank approximation r satisfies

    r(b) < r(b^c) < k

for one standard c. The same conclusion over T+B+CC holds assuming T proves L₂ and fails to prove Batch. In the first case V verifies the polynomial window. In the T case its verified selector supplies the window internally by [PI-118](../../proofs/unknown95.md).

Indeed in the model just constructed let r(b) maximize the number of distinct misses through b by the L99a solver, truncated at k. PI-118 forces a distinct miss above b through b^c for a common c by absorbing constant factors. The bounded maximizers extend by this pair. Use F(0,0), and for positive j use the first horizon where r reaches j, checking the previous horizon when nonzero. This is open using the fixed maximization term. Bounded minimization and the displayed growth give all stated properties.

Even a single circuit that is required to return F's unique value **only on points of its domain**, with arbitrary behavior elsewhere, would contradict cofinality by its output width. Every total relation still has a circuit by L108a. For the V example, F's domain can also be required to contain any prescribed standard finite initial segment by the same growth, but k itself cannot be standard. The T proof comparison should not be confused with extraction from V of an externally correct FP refuter.

**Precedents and limits.** Compare [Enayat, p. 1](https://www.impan.pl/shop/en/publication/transaction/download/product/89230#page=1) for ordinary Σ₁ collection. The saturation argument is elementary. The additional circuit conclusion uses SAT search from the omitted batch. Parent repository §§96–97 already distinguish bounds on formula size from actual collected strings for special history failures. The fixed-clock speedup note and Paper 5 have different program and exponent quantifiers. L99a gives a rank cut and X102b supplies cofinal-preservation tools. Here even all the CC axioms simultaneously can hold with that rank obstruction under the indicated gap hypotheses. No priority claim. Run the inherited suite from atg with `python3 -B verify.py --lean`. It does not verify the model arguments.

The unresolved step is to exploit a property of this particular partial relation allowing it to be covered by a total relation with a checkable default when the rank is absent. Neither ordinary total collection nor the new circuit scheme implies that step here. No proof of PB ⇒ Many or independence under P ≠ NP follows.
