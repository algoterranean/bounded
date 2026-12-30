# Cycle 1100 — five literal internal side proofs; one exact residual

## Outcome

The preceding result has now been sharpened from an upper argument using the entire true universal PV theory to one using only one explicit standard-true universal correctness law in addition to the literal PV arithmetic and a single Σ₁ᵇ-minimum instance. Five separate arithmetic side conditions are no longer assumptions: actual `Derives` proof objects in the project's binary-PV calculus establish them. The original closed geometric statement Γ, `GeoCutPVSentence1099.cutStatement`, and the actual attained-cost minimum axiom are unchanged.

This is **not** yet a proof in bare T₂¹. The remaining universal law is a concrete acceptance equation about the exact formed verifier. It has been checked in the standard model, but we have not derived it from the intrinsic arithmetic axioms or from Σ₁ᵇ induction. We therefore do not claim an unconditional separation of PV₁ from T₂¹ (nor a P vs NP result).

## Exact theorem

Let B(a)=2^|a|; C(q,n,a,s) be the exact nonnegative uncut-weight cost from Cycle 1099. Let N′(q,n,a,s) be the exact best-flip candidate constructed by bounded notation recursion with a tightened cap B(a), and let L′(q,n,a,s) be the exact rank-one lift with a zero-clock cap B(a). The former equals the previous neighbor on every standard feasible sign word s≤B(a); the latter equals the previous lift on every standard input. Their caps are inserted through existing primitive bounded notation recursion, not treated as new arithmetic assumptions. They do not change Γ, the original rank verifier R, or the actual minimum instance M_C.

The sole remaining external correctness law is the universal closure of

    s≤B(a) ∧ C(q,n,a,s)≤C(q,n,a,N′(q,n,a,s))
      ⇒ R(q,n,a,L′(q,n,a,s)) = 1.

It is named `GeoCutPVResidual1100.closedResidual`. `closedResidual_standard` proves it true in the actual standard structure. Under that axiom plus `GeoCutPVMinTheory1099.closedMin`, `residual_min_implies_cutStatement` proves Γ for every structure satisfying the project's actual named binary-PV axioms. Consequently, ordinary first-order completeness externally yields the deductive consequence PV-formalization + closedResidual + closedMin ⊢ Γ. In the textbook setting the bounded minimization instance is supplied by T₂¹; the remaining correctness law still needs a derivation in that theory. No checked syntactic completeness theorem for the project's one-sorted calculus is being assumed.

Five actual PV derivations are bundled as `GeoCutPVInternalSideLaws1100.closedSideLaws_derived`: (1) seed 0≤B; (2) exact cost upper bound by the specified formed term U=(n²+1)(a+1); (3) tightened neighbor bound ≤B even without candidate feasibility assumption; (4) capped rank lift bound ≤B; (5) literal verifier parameter reorder equality. The proof objects use ordinary natural deduction, the original base axioms, the composed-symbol defining equation, and the literal notation-recursion bound axiom. The proof object for this bundle does not import any semantic correctness of standard computations.

## Checked Lean modules

- `GeoCutPVInternalCore1100`: actual PV-axiom-model composition and notation-cap laws; literal seed and reorder proofs; actual arbitrary-model sum and cost bounds.
- `GeoCutPVInternalCaps1100`: tightened neighbor standard equality on feasible candidates, zero-clock capped lift equality on all standard inputs; actual PV-model bounds for both.
- `GeoCutPVResidual1100`: exact single residual universal formula, its standard truth, and its arbitrary-model consequence with the same actual minimum instance and unchanged Γ.
- `GeoCutPVLiteralBounds1100`: genuine typed proof combinators for substitution, composition, notation-cap and equality transport; literal cost bound proof, reordered cost law and both tight bounds, with no semantic assumption.
- `GeoCutPVInternalSideLaws1100`: actual combined closed deductive proof of all five side laws.

Independent replay: five modules, 53 theorem declarations, 65 explicit named declaration lines, pinned Lean 4.26.0. No sorryAx or failed modules; all C1093–1099 source manifests checked unchanged. Previous independent Python finite-control results reproduced byte-for-byte.

## Why the remaining work is nontrivial

The only missing universal formula is concise, but the correct proof of it has substantial content: the composed arithmetic functions must be shown correct in arbitrary models of the exact PV presentation, not merely on natural numbers. The checked *standard* chain behind it is `liftCode_accept` → `no_strict_improvement_accept` → `formed_cost_min_accept` → `cost_min_iff_local` and ultimately the exact formed rank and local verifier. Its mathematical ingredients are all routine finite combinatorics, but the internalization is not yet in the repository:

1. **Binary comparison and packed operations:** derive open comparison/equality tests against the model's relation, bounded indexed bits, shifts, truncation and exact digit reads, rather than invoking `Nat` operations. `BinaryPVCompare.le_exact`, `GeoSISPVArithmetic1096.cell_exact` and `GeoCutPVCorr1099.corrCode_bit` are currently standard proofs, not internal arbitrary-model theorems.
2. **Accumulation correctness, not just cap:** prove modular-sum and unmodded-sum invariants with length induction from the actual notation equations; bounds are now internal, but identities like `incidentCode_exact` and `costCode_exact` are still standard.
3. **Sign/cut correspondence** in the object theory: show the emitted bit matrix obeys all rank equations and that each incident signed inequality corresponds to an exact objective difference under a represented sign flip. The current `costVal_cast` proof uses finite sums in the standard model.
4. **Best-neighbor correctness:** internalize the prefix argmin invariant and conclude every vertex fails to improve when the selected candidate does not improve. Standard `nextCode_optimal` is already checked, but not in the object calculus.
5. **Assemble without external correctness assertions:** apply these invariants to the actual formed verifier and derive the residual equality itself. Then use the existing minimum implication. Work in the identical sentence rather than replacing Γ with a syntactically different fixed-point claim.

The largest uncertainty is proof-engineering effort, not an identified mathematical obstacle to the truth of the upper result. A direct standard proof of bare T₂¹ local MaxCut existence by bounded minimization is plausible and in line with Buss–Krajíček [Theorem 5.2](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Si2Ti2sep/paper.pdf); its exact translation into the arbitrary-model formed-code arithmetic remains the work. The last formula may be provable well below T₂¹, but no such derivation is assumed here. Further expanding geometric variants would not address this gap.

## Recommendation

For a publication-quality result now, the unconditional V⁰–TV⁰ result of Cycle 1098 (with the exact theorem note prepared in Cycle 1099) is the cleanest endpoint. Cycle 1099 supplies an equally natural but conditional PLS-strength geometric principle; Cycle 1100 substantially improves the upper verification by discharging every side obligation except a single exact checker-correctness law. Keep the stronger result explicitly conditional until the internal proof is done. Pause exploratory automated loops here: the next work is a targeted, potentially substantial formalization task, not another search for geometric variants. Source checkpoint and dependency roadmap let the project resume precisely at this bottleneck.
