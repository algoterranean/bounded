# Cycle 1104 — full internal geometric local-optimum theorem

## Main theorem (kernel checked)
In every structure M satisfying the actual binary-PV axiom scheme AxModel M, the ordinary induction scheme for open formulas OpenINDModel M, and the ordinary single-block bounded-existential and bounded-universal open-matrix induction schemes OneBlockINDModel M, the original **unchanged** literal sentence GeoCutPVSentence1099.cutStatement holds.

The theorem is ATG.GeoCutPVModelMinimum1104.cutStatement_internalM:

    theorem cutStatement_internalM (M:Structure)(h:AxModel M)
        (hi:OpenINDModel M)(hb:OneBlockINDModel M):
        Holds M Fin.elim0 cutStatement

Unlike Cycle 1099, no true universal correctness law is assumed. Unlike Cycle 1100, the exact residual acceptance law and the attained-minimum premise are both proved internally. Unlike Cycle 1103, the actual local-optimality checker, not just the rank checker, is now covered. No replacement search relation or standard natural-number evaluation is used in the internal proof.

## Proof breakdown (all actual formed codes)
- GeoCutPVModelEntries1104: actual weight reads via represented MSP/modulus, symmetry and bounds; actual upper-triangle cost and incident entry semantics, positive product cap.
- GeoCutPVModelFlip1104: exact actual packed single-bit flip, its size/cap and Boolean/XOR laws.
- GeoCutPVModelBest1104: exact actual tight neighbor selector recurrence and proof that its output costs no more than each represented single-vertex flip. Uses a fixed-index open PIND invariant.
- GeoCutPVModelPrefix1104: actual prefix clock, made by MSP and represented subtraction rather than unrepresented exponentiation; exact length, parent, and sum-prefix recurrence.
- GeoCutPVModelCostPrefix1104: positive guard moduli, no wrap, frozen tail, exact prefix term interpretation for the original cost and incident sums.
- GeoCutPVModelProgress1104 and GeoCutPVModelProgressStep1104: exact row-major traversal and represented progress counter; the incident subsequence visits (j,v) for j<v then (v,j) for j≥v, counting the zero diagonal. It increments exactly at those positions, starts at 0 and ends at n.
- GeoCutPVModelEnergyEntry1104: exact pointwise balance of original/flipped upper-triangle cost and complementary incident summands; unchanged cost away from the flipped vertex.
- GeoCutPVModelEnergy1104: one literal open ordinary-induction invariant synchronizes flat cost prefixes and incident prefixes. exact_energyM proves, in M, C(s)+I₁(v)=C(flipᵥs)+I₀(v), using the actual codes. This proves that non-improvement implies I₀(v)≤I₁(v).
- GeoCutPVModelResidual1104: actual localT accepts at a cost minimum, so the actual capped lift passes the full verifier. closedResidual_internalM is the exact original closed residual, now proved without external standard-truth premise.
- GeoCutPVModelMinimum1104: generic attained minimum from actual single-block bounded universal induction. If no minimum exists, induction says every attained feasible cost is ≥ every represented number, contradicting the successor of an attained cost. closedMin_internalM and cutStatement_internalM conclude the original Γ.

## Significance and limitations
The geometric result is a native normalized rank-one sign-correlation local-optimum principle, with standard search equivalent to weighted FLIP-MaxCut (PLS-complete in the cited external literature). It is **not** global MaxCut, P≠NP, or a claim that all rank-one tensor problems are PLS-complete. The previously established conditional lower side remains: if PLS is not contained in FP, the standard-true Γ is independent of the true universal PV theory and corresponding weaker theories with appropriate witnessing. The new upper side no longer needs true universal PV correctness premises. The exact Lean statement is an arbitrary-model theorem for its explicit arithmetic/induction schemas; the standard textbook T₂¹ reading needs a final interpretation/completeness and language audit, and the external Herbrand/Buss/PLS-completeness metatheorems have not been mechanized by this cycle. The native model proof is complete, not a syntactic Derives object in the repository calculus.

This is a meaningful closure of the technical objective, not a new unconditional complexity-class separation. Classical FLIP-MaxCut completeness and T₂¹ PLS witnessing are known; novelty is the exact geometric encoding and internally verified model-level reduction, to be assessed against prior work rather than claiming the classical theorems as new.

Audit: 11 new modules, 89 theorem declarations, 121 named declaration lines. Every prior manifest verified unchanged; C1099 Python controls replayed exactly. Fresh Lean replay of the 176-entry dependency DAG (11 new modules rebuilt, prior source-hash paired caches checked). No sorryAx or errors.
