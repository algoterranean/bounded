# Cycle 1101 — internal foundations of the actual checker

## Outcome

The remaining correctness law from C1100 concerns actual binary-PV programs on arbitrary models, not merely their standard evaluation. This cycle derives a substantial part of the missing infrastructure directly from the literal PV base and defining axioms, with explicit ordinary induction schemes. **The formed comparator's entire recursion is now correct in arbitrary such models whenever its supplied clock is at least as long as both operands.** Previously this result was checked only on standard Nat values. This is an essential interface for the actual legal-input, rank, incident-sum and local-optimum checks; it is not another geometric variant.

The original cut existence Γ, its cost-minimization upper interface and its single acceptance residual remain unchanged. The residual is not yet fully derived, and bare T₂¹ totality of this exact formal sentence has not been claimed.

## Precise base and induction scope

`AxModel M` means a structure satisfies the project's actual typed binary-PV axioms (base12, composed symbols, bounded notation axioms, open PIND). `OpenINDModel M` adds ordinary induction for actual open formulas with parameters. `OneBlockINDModel M` supports the explicit one-bounded-existential and one-bounded-universal open-matrix ordinary induction instances. These are the only added induction classes used; we do not assume full bounded induction, induction on arbitrary Lean predicates, a standard-number representation, nor true universal arithmetic. The use of both Σ₁ᵇ and Π₁ᵇ instances is textbook-justified by Buss's *Foundations of Bounded Arithmetic* [thesis, §2.6](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/Buss_Thesis.pdf) and [Handbook chapter](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf), which describe the induction equivalences and introduction of polynomial-time function symbols in the expanded language. The Lean theorems state the actual model schemes explicitly; full fidelity of the textbook presentation to the repository calculus remains separate from these checked implications.

## Main newly checked results

1. **Discrete arithmetic inside arbitrary models.** Zero/successor and addition/multiplication/MSP recurrence laws, successor nonzero, right-order monotonicity, reflexivity, both addition lower bounds, total order, successor comparison cancellation, successor injection, predecessor existence, antisymmetry and transitivity. Crucially predecessor/antisymmetry use only explicitly bounded one-block induction, not an unbounded induction principle hidden in a semantic assumption.
2. **Bounded notation recurrence inside arbitrary models.** `notation_zeroM`, `notation_evenM`, `notation_oddM` follow directly from the printed recursion axiom instances with their stated cap hypotheses. For a nonzero model element the exact even/odd binary decomposition exists.
3. **Formed Boolean operators.** The exact `chooseCode` is a genuine conditional in every such model (`choose_exactM`); `notCode` and `nzCode` have their precise zero/nonzero semantics; bit and least-significant-bit outputs are exactly the model's 0 or 1, not an unspecified magnitude or assumed oracle.
4. **Exact shifting and length.** Double multiplication is injective, even values cannot equal odd values, binary parent is unique, and `msp_nextM` identifies the shift at j+1 with one additional actual model half. The model binary length decreases exactly by one until zero. `len_shift_sumM` proves j+length(ms a j)=length(a) when the shifted word remains nonzero, and `msp_after_lenM` proves the actual shifted word is zero at every index at least its represented length. `bit_decompositionM` connects the genuine formed bit code to exact model parity and the next high part.
5. **Exact comparator step and loop.** `leStep_exactM` proves the literal comparator step keeps its old flag on equal bits, otherwise records the smaller bit. `comparison_step_invariant` proves correctness of the low-to-high lexicographic recurrence with the standard binary order properties established internally. `compare_loop_invariant` iterates that invariant using the actual literal open PIND axiom on the genuine clocked code, not induction on a standard runtime or external list. Finally `comparison_flag_correct` states:

    if length(a)≤length(c) and length(b)≤length(c) in the model,
    then M.func leLoop(c,a,b)=oneM iff M.le a b.

This theorem is exactly about the repository's formed `leLoop` used by `leCode`. To complete `leCode` itself, the outstanding interface is the clockAdd length guarantee for its actual composed clock term. This is now a sharply isolated objective rather than the whole comparison algorithm.

## Verification and dependency mapping

- `GeoCutPVModelArith1101` — concrete model primitive operations, open induction helper and recurrence/order bootstrapping.
- `GeoCutPVModelRecursion1101` — actual zero/even/odd equations and nonzero binary cases.
- `GeoCutPVModelBool1101` — internal conditional, negation, nonzero, LSB and bit semantics.
- `GeoCutPVModelOrder1101` — total discrete order and one-block induction helper; predecessor, antisymmetry and transitivity.
- `GeoCutPVModelDouble1101` — double/order/parity uniqueness and actual MSP step.
- `GeoCutPVModelLength1101` — addition/order cancellation, exact length-shift invariant, bit decomposition.
- `GeoCutPVModelCompareStep1101` — actual Boolean comparison and stage flag semantics.
- `GeoCutPVModelCompareInvariant1101` — exact preservation of lexicographic invariant.
- `GeoCutPVModelCompareLoop1101` — literal PIND proof of the comparison-loop invariant, correct on sufficient actual clocks.

All nine modules replayed, 107 theorem declarations, 129 named declaration lines. Pinned Lean 4.26.0; no sorryAx or failed modules. Previous manifests unchanged and previous Python controls reproduced exactly.

## Next targeted loop (not another geometry variant)

1. Derive length of the actual `clockAdd` using the base smash recurrence, ordinary arithmetic induction, binary half uniqueness and open PIND. In particular, prove length(sh a one)=length(a)+1 and that multiplication of these represented powers followed by one half yields length(a)+length(b). This should discharge the condition of `comparison_flag_correct` for the actual `leCode` without new universal correctness assumptions. Then internalize `eqCode` using antisymmetry.
2. Derive the pertinent `clockMul` and bounded indexed shift/packing laws. Reuse the established notation-stage model theorems; preserve exact formatted codes.
3. Progress the literal modular arithmetic, guarded sums, cost and rank-correlation acceptance chain from C1100. Do not replace Γ with a different local-optimum sentence. The eventual target remains the one residual checker-correctness equality in arbitrary T₂¹ arithmetic models. No claim of PV₁/T₂¹ unconditional independence beyond the established conditional result.

Prior-art note: the unconditional C1098 geometric characterization contributes the exact rank-one family and checked reversible weak-base interpretation. Cook–Nguyen already establish TV⁰ via MCVP and Horn comprehension; the existence of one endpoint axiom and the logical independent-proper-subtheory corollary are not alone novel. See the C1099 academic note.
