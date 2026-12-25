# PI-104 · One finite window for the full variable deadline

PI, Cycle 80. Use [PI-95](clocks73.md), [Z78a](../results/Z/cycle78.md) and [L78b](../results/L/cycle78.md). Compare [PI-96](dialogue73.md). The exponent k≥1 is binary. The program e retains exact native conventions and the pair y=(F,a) is marked. A full clock c has |c|=(n+2)^k where n=|F|. L* asserts ∀e ∀k≥1 ∃y ∀c [G(y) ∧ (¬C(n,k,c) ∨ ¬Hit(e,F,c))].

Put M=|e|+|k|+2 and, for each **fixed standard** j≥1, write

    b_j = M^((k+2)^j).

These abbreviate proposed lengths. Define H_j by

    ∀e ∀k≥1 ∀z ∃y [ |z| < b_(j+1) OR
         (|y|≤b_j AND G(y) AND e misses F at the full deadline) ].

On a long enough z evaluate the miss using its truncation to the exact clock. The matrix is a PV test. For n≤b_j, n+2≤M b_j and (M b_j)^k≤b_j^(k+2) since k≤2(k+2)^j. Compute the exponent (k+2)^j as a binary number and use capped powering on the supplied length. Invalid programs have the same default failures as PI-95.

**Theorem.** Let T be PV₁ and Γ any set of universal closures of bounded PV formulas. Then

    T+Γ proves L*    iff    for some standard j≥1, T+Γ proves H_j.

Each side agrees with adding full bounded induction. For the right side the comparison concerns existence of a j, with a possible change of j. A counterexample separates the two proof questions.

## Proof

If H_j holds in a model with a perfect e,k for the full clock, the successful response to a tautology longer than any supplied length permits construction of its k-th power by truncation. Two further fixed factors of that length give its (k+2)-nd power. Start at M and repeat j+1 times. Thus the guard is active at e,k. Its proposed failure contradicts perfection by uniqueness of clock length and deterministic simulation. The capped scan and fixed composition identities follow by the explicit buffer arguments of [PI-95](clocks73.md) and [X74c](../results/X/cycle74.md). This proves sufficiency in T.

For necessity suppose no H_j is provable. For any finite set of indices a countermodel for the largest index has the same program e and k succeeding on every good pair through its b_j. By truncation it supplies earlier exact lengths and tests. Caps project and verified success depends only on clock length. Compactness gives one model containing all these lengths with the same e,k passing every standard window.

Retain all elements of bit length at most some b_j. This polynomially closed initial cut is a PV substructure. Every bounded formula with retained parameters agrees by initiality and closure. Thus all premises persist. For any good pair in the cut choose a standard j covering its bit length. Its exact successful clock is still in the cut since its length is at most b_(j+1). This gives ¬L*, contradicting the proof. PI-95 gives the bounded induction comparison for L*. The converse with bounded induction and any H_j uses the same sufficiency.

## Scope

This covers U, TT, J, D, K and all true universal closures of bounded PV formulas. For a finite list of additional premises ∃u∀v B(u,v) with bounded B there is a relative variant. Include the bit lengths of the witness tuple u in M. Quantify over u universally in the modified window assertion and condition it on ∀v B(u,v). A countermodel now supplies witnesses that survive passage to the cut. Conversely instantiate these witnesses before obtaining the buffers from a perfect program. This relative test need not be open.

For U this recovers the finite polynomial exponent of k in [PI-96](dialogue73.md). With unary premises the guarded assertion is an open search problem on arbitrary supplied inputs. The forward extraction of [L78c](../results/L/cycle78.md) and the repair of [PI-103](density79.md) apply without total exponentiation. See [PI-105](advice80.md).

This cut differs from the ordinary polynomial-height cut of Z78b, where only standard degrees can be perfect. The earlier doc/paper/pv1/conditional-independence.tex, Proposition 8 tests padding at one fixed program. No step converts nonproof of L* to nonproof of L₂. See [finite checks](../experiments/repair78.py) for guard sizes.
