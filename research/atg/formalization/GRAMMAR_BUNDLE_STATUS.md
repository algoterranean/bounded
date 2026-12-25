# Cycle1034 — exact physical membership and complete literal grammar bundle
Pinned Lean 4.26.0 and Mathlib v4.26.0 exact compilation, all four files
exit0. Audit GRAMMAR_BUNDLE_AXIOMS.txt: 33 theorem declarations, only
standard foundations or axiom-free. No sorry/custom axioms.

* GrammarProjection (4): checked shared field final bits are exact values;
  RuleAt physically reads the actual tag and final certified variable fields.
  Exact per-row equivalence to actual decodeRule, and exact all-record
  existential membership equivalence to decoded rule-list membership.
* GrammarRuleProjection (7): literal bounded projectionMatrix checks
  terminal and binary rule arrays T,B exactly against the actual physical
  records via bounded existential row search. Standard semantics,
  exact RuleRelation against any successfully decoded grammar, and
  explicit canonical polynomial-size T/B array construction.
* GrammarBundle (7): single literal bounded formula bundle comprising the
  exact whole grammar validator (width, header, physical rows), exact rule
  relation projection, marked input, complete arbitrary CYK checker, and
  exact root-versus-P2Raw agreement, including empty root epsilon.
  Standard arbitrary grammar sound decoding and exact rule relation,
  complete grammar certificate construction; marker/root/target semantics.
* GrammarBundleCut (15): genuine coordinate full bundle agreement for
  G_J below its horizon. Actual polynomial-cut closure verified for q,
  width, rule count, terminal width-power value, shared decoder, width,
  terminal/binary arrays and complete CYK array. Actual fixed literal
  G=[code J_i] with all fixed grammar arrays in the canonical cut.
  cut_bundle_total_internal proves for **every actual internally marked**
  word/length in the cut, an actual retained complete CYK array C satisfies
  the entire single literal bundle, with that same fixed G and grammar
  arrays. No coordinate hypotheses remain. standard_bundle_failure
  proves for arbitrary fixed valid grammar parameters and arrays,
  genuine nonempty canonical marked input on which NO supplied C can
  satisfy the identical bundle (standard complete CYK uniqueness plus
  actual finite CNF pumping).

This resolves the core semantic model-versus-standard contrast for a
full literal body, not just an indexed grammar or external parser. To
claim the exact closed manuscript N_total/N_fail theorem still requires
forming/checking the closed FullFormula quantifier binders and exact
standard- and cut-model sentence truth via those binders, including
arbitrary valid grammar certificate quantification, and the final
V0/TV0 soundness inference. For N_fail need explicitly derive arbitrary
supplied cut CYK agreement, not merely existence of a correct C.
No closed independence or PV1 lifting claimed yet.

Build after GrammarPhysicalRows in the separate official Mathlib checkout
with pinned PATH and LEAN_PATH=BUILD:
    for m in GrammarProjection GrammarRuleProjection GrammarBundle GrammarBundleCut; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean"
    done
bd0ee6b5a6e6b86002243f106c89cacd008067999274a7921181d35514cc6ddd  research/atg/formalization/GrammarProjection.lean
bc5802ab4e86e7c077b04c716b96da633bb01654629adf97933cefe48a316958  research/atg/formalization/GrammarRuleProjection.lean
3284147c75b032f736010eada6f5265784eaf5d67332364984d6d890684594e1  research/atg/formalization/GrammarBundle.lean
8d182dfd8c31eea27f185e36e7c94b506dc9abc3957adfd4c348c0b9d544ac00  research/atg/formalization/GrammarBundleCut.lean
