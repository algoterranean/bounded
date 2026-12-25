# Cycle1036 — actual closed N_tree independence

Six new source modules all compiled exit0 in the pinned Lean 4.26.0
and official Mathlib v4.26.0 chain. GRAMMAR_CLOSED_TREE_AXIOMS.txt has
39 exact theorem audit lines (10+9+1+5+6+8), foundations only or axiom-free.

- GrammarParseNodes: actual complete ordered CNF parse tree nodes with
  exactly 2n−1 rows, root span [0,n), proper child splits, both children
  at strictly later indices, parent/forward consistency and unique
  nonroot parent. Genuine ordinary Derive iff an actual tree fulfils
  these local checks. Actual constructive flattening proof uses typed
  finite derivation trees, not an assumed parse oracle.
- GrammarParsePacked: exact one-hot complete node record decoding
  into actual functions and encoding, all actual numerical fields
  fit cap=q+n+N+1 after harmless leaf pointer normalization, canonical
  packed array length ≤pair(pair(N,6),cap)+1.
- GrammarParseFormula: one literal old-language bounded-number formula
  parseMatrix, exact standard semantics of full packed checks.
- GrammarParseCorrect: arbitrary supplied checked packed parse entails
  actual ordinary Derive; every positive ordinary Derive yields a
  canonical polynomial-size full packed checked tree. Actual terminal
  and binary membership use the prior certified ordinary G rule projection.
- GrammarTreeBundle: the literal tree body handles n=0 only by epsilon,
  n>0 by full parseMatrix and bounded count N≤2n (enforces N+1=2n).
  Actual standard arbitrary soundness/completeness and coordinate
  grammar-horizon behavior. In the real canonical cut, every actual
  internally marked word satisfies P2Raw iff some actual supplied packed
  parse tree is valid. Positive trees are retained by an explicit
  polynomial bound, negative false parses excluded by actual bounded
  Łoś and standard soundness. This is not merely CYK existence.
- GrammarClosedTree: actual closed FullFormula N_tree with bounded
  grammar/certificate validation, forall marked input, iff existence
  of full actual packed positive parse. Generic quantifier-reindex
  semantics, standard no total agreement via checked CNF pumping,
  actual cut total agreement, and two-model checked proof soundness.
  `N_tree_V0_independent` and `N_tree_TV0_independent` are fully checked,
  unconditional, no P≠NP hypothesis.

Thus three distinct literal formulations N_total, N_fail, N_tree of
Paper I's natural grammar flagship are kernel-checked two-sided
independent in the actual V0 and V0+MCVP TV0 presentations. Same
explicit grammar/certificate realization throughout. No claim for
all alternate encodings, PV1 transfer or genuine named polynomial
function N_term until separately completed.

Build after GrammarClosedFail in pinned separate Mathlib checkout:
    for m in GrammarParseNodes GrammarParsePacked GrammarParseFormula GrammarParseCorrect GrammarTreeBundle GrammarClosedTree; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean"
    done

edf4a98271999ef9abb2294ebd1254570bd96d45fe90b09aae5b4d7104026aac  research/atg/formalization/GrammarParseNodes.lean
c3121781b8db4cbb1b3074ee868956e91df363f1e857e90bd4912bf3e746822f  research/atg/formalization/GrammarParsePacked.lean
45dfcee01c9486f9cacf2cdd1e999b1c66f5f8059303b431d70bd79d924cfdd4  research/atg/formalization/GrammarParseFormula.lean
015739d0ae20271a0ffc8c70576495a618b33a208287dade0a36e3a15dcbd441  research/atg/formalization/GrammarParseCorrect.lean
b7d8378e160648bf8ed30f3d0ae121b7413f9f59b14ab8048a4f1db8cb9ed552  research/atg/formalization/GrammarTreeBundle.lean
b059e2251d15230112eb2b3780638e5839a0786d796ae43b184c74a03fcf2a1b  research/atg/formalization/GrammarClosedTree.lean
