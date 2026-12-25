# Paper I thm:revdfa — Cycle1069 actual custom-calculus closure

Seven new immutable modules, 56 theorem prints, all verified by pinned
Lean 4.26.0, no sorryAx or custom axioms. Independent replay requested.
This closes the previously missing literal published SinglePATH,
syntactic proof transfer, and VTC0 side in the specified mathematics.

- NguyenGraph9: literal paired-edge encoding, actual two-way rectangular
  graph construction, normalized graph rejects every out-of-range pair,
  genuine arbitrary input graph does not assume out-of-range bit absence,
  empty string exists, zero-size graph and empty sequence cases.
- NguyenTotalRead4: actual bounded induction gives total least-marked
  sequence getter with length fallback (exact Definition 2.20), for
  arbitrary represented strings including malformed.
- NguyenAxiom8: exact bounded old-language elimination of the numeric
  sequence terms in Nguyen's Definition 3.33, including paired edges,
  malformed graph branch, length bound pair(a,a), and a=0 convention.
  The thesis display preceding the definition has an apparent dangling
  P iff typographical artifact; we formalize the two displayed defining
  cases (malformed gives empty, functional graph gives actual path),
  as intended by the surrounding prose/Proposition 3.32. Both actual
  old-language directions to the manuscript onehot SinglePath checked
  in every arbitrary V0 model. Reverse uses generated normalized graph
  so any actual sequence edge forces both coordinates in range.
- ProofTransfer10: uses previously kernel-checked custom calculus
  literal_complete (LiteralOpenCompleteness.lean), not an externally
  assumed completeness principle. Explicit Provable V0.Axiom:
  v0_proves_nfin_iff_php; v0_proves_wfin_iff_run;
  v0_proves_wl_iff_run; v0_proves_wl2m_iff_run;
  v0_proves_run_iff_onehot; v0_proves_onehot_iff_nguyen;
  v0_proves_run_iff_nguyen; v0_proves_wfin_iff_nguyen;
  v0_proves_wl_iff_nguyen (both variants).
- NguyenIndependence10: genuine standard truth and actual unlike-prime
  countermodel proving unconditional two-sided independence of literal
  published Nguyen SinglePATH. All six exact assertions (W_fin, W_L,
  W_L^2m, RUN, onehot SinglePath, published SinglePATH) independent
  in full separately fixed prime subpower theory, and actual specified
  proper rational anchored stages and their union, bare proper stages,
  and bare V0. No claim of ALL intermediate theories or TV0/PV1.
- PHPTransfer7: exact theorem-level proof and independence equivalence
  between NFin/PHP in any extension of V0. Exact independence transfer
  to published SinglePATH for all W variants in any such extension.
- NguyenNUMONES8: literal published VTC0 axiom (Definition 3.3),
  actual seq semantics, bounded induction count values never exceed
  actual index, bounded comprehension yields genuine CountRows, and
  prior direct counting proof implies PHP and NFin. Both
  vtc0_proves_php and vtc0_proves_nfin are actual syntactic theorems.

Primary source: Phuong Nguyen, Bounded Reverse Mathematics, doctoral
thesis (2008), pp.20,22,26,50 (Eq2.3, Def2.20, Def3.3, Def3.33).
https://www.cs.toronto.edu/~pnguyen/studies/thesis.pdf

Remaining literature dependencies, explicitly not Lean-proved:
Ajtai bare V0 PHP nonproof (the exact NFin transfer is now proved);
VNC1 proves NUMONES (published VTC0 inclusion, not separately
mechanized). All other main statements of thm:revdfa now have exact
literal semantics, model proofs and where asserted syntactic proofs
and actual theory-model nonproof. The bare PHP independence and VNC1
provability claims rest on the cited prior literature, not on added
axioms in our Lean developments.
