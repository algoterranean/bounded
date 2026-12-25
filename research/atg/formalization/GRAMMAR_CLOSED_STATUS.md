# Cycle1035: actual closed literal N_total and N_fail independence

**Verified milestone.** After restoring Cycle1034 and reinstalling pinned
Lean 4.26.0 and official Mathlib v4.26.0, the full prior grammar dependency
chain recompiled. GrammarClosed.lean and GrammarClosedFail.lean both
compiled exit0. GRAMMAR_CLOSED_AXIOMS.txt contains all 24 new theorem
audit lines (18 + 6), standard foundations only or axiom-free, no
sorryAx or custom axioms. Minor lint warnings remain.

## Exact presentation

The quantified ordinary grammar is its actual marked raw byte string G,
with its explicit bounded validator certificates q,w,m,e,z,D,W,T,B.
D is the shared polynomial field-prefix array, W the bounded width
array, T/B the exact terminal/binary projections. All are genuine
parameters, not oracle predicates. The verified bounded body includes
the full actual grammar validation and projection, marked input guard,
complete arbitrary ordinary CYK array C, and root versus P2Raw.
GrammarClosed forms:
- TotalSentence: existential fixed valid grammar and decoding/projection
  data, then for every actual marked n,F some complete C with agreement.
- N_total: negation of TotalSentence.
- N_fail: for every supplied valid grammar and decoder/projection data,
  existence of an actual marked n,F and complete supplied C with
  root disagreement.

The binder order is z,e,m,w,q then B,T,W,G,D; inner n,F,C. Reindexing
uses the actual capture-avoiding subBound operation. Generic semantics
proved for arbitrary model and arbitrary outer environments, removing
any hidden dependence. The literal extra certificates realize the
manuscript's bounded checked-grammar presentation; this does not
assert equivalence inside all theories to every possible alternative
single-symbol or trace-free grammar formulation.

## Closed proof results

GrammarClosed:
- 11 generic reindex and sentence-semantics theorems for the actual
  FullFormula calculus.
- grammar_invariant: grammar validity independent of input length and C,F.
- std_eval: exact descent to actual standard Nat/finite-word evaluation.
- std_total_false: for every fixed valid grammar, an actual standard
  nonempty error precludes **all** supplied CYK agreement certificates.
- cut_valid and cut_total_true: one actual fixed retained literal G_J,
  with complete grammar/decoder/projection certificates, is valid and
  agrees on every internally represented marked input in the actual
  canonical polynomial cut.
- N_total_TV0_independent and N_total_V0_independent: neither the closed
  sentence nor its negation is provable, by two actual models and
  checked proof-calculus soundness.

GrammarClosedFail:
- std_fail_true: genuine standard complete-CYK failing array for every
  valid ordinary grammar certificate.
- cut_eval_coordinates: general actual bounded Łoś transfer at the
  fixed grammar bundle and arbitrary supplied array.
- cut_arbitrary_agrees: on every actual internally valid marked cut
  input, **any** supplied C satisfying the complete CYK checker has the
  correct root. For nonempty words use actual standard complete-array
  uniqueness at U-large coordinates; empty input uses epsilon=0.
- cut_fail_false, N_fail_TV0_independent, N_fail_V0_independent: actual
  countermodel and standard truth then checked soundness give both
  directions of independence.

Both theorem families are unconditional; no P vs NP hypothesis,
complexity barrier conjecture, unproved arithmetic compactness axiom,
or missing-CYK-history trick is used. TV0 means the checked literal
V0+MCVP presentation with the earlier cited Cook–Nguyen equivalence;
the proof-system is the checked actual two-sorted calculus. The exact
single-sorted PV1 lifting, N_tree full packed positive-tree formulation,
N_term genuine FP evaluator formulation, and all presentation translations
are still separate obligations. Do not claim all of Rev941 is formalized.
No external mathematical novelty assertion follows from kernel checking.

## Reproduce after GrammarBundleCut with pinned PATH and LEAN_PATH=BUILD

    for m in GrammarClosed GrammarClosedFail; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean"
    done

fdf5a8b32454e7ece0b95213fbe420cd17b19c3bbf8c8a892e2f9603b921e187  research/atg/formalization/GrammarClosed.lean
0b277e927e9064ac11c511fff02894e91c8cbbfde1edc67626a6ec753ba15052  research/atg/formalization/GrammarClosedFail.lean
