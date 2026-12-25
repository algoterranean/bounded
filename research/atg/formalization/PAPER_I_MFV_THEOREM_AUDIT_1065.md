# Paper I Rev941 source audit after MFV closure (Cycle1065)

## Completed manuscript theorem thm:mfv

Exact source: PAPER_I_Trace_Independence_Rev941.tex, lines 326–356,
theorem "Formula-value terminal totality". For each separately fixed
prime p, both the ordinary polynomial terminal assertion and clock-free
counterpart are unconditionally independent in the exact indicated
subpower-grant theory. This theorem is now proved in Lean including
both signs and standard truth, with actual marked syntax and genuine
native machine traces. No extra custom Lean axiom, no sorryAx.

- Actual marked heap raw format, domain and represented full array:
  PaperIMFVSyntax; actual source AProgram, PaperIMFVNamedSource.
- Actual same-hull full equivalence to represented prefix:
  PaperIMFVReverseProgram.actual_named_mfv_iff_prefix. This builds
  both the actual polynomial labeled monotone source heap and complete
  reverse Y from an existing modular prefix, not a standard-only
  recursion or ambient truth oracle.
- Actual literal MFVTDec/MFVUDec (ordinary degree and supplied clock,
  actual first-terminal history, valid MFV inputs) and semantic
  interpretation in arbitrary models: PaperIMFVDecisionSyntax.
- Actual source validity inside the represented model:
  PaperIMFVNamedValid.actual_named_mfv_valid.
- Actual unlike-prime finite avoidance and fair terminal boundary
  schedule on the MFV family; actual full theory model falsifies both
  statements: PaperIMFVTerminalModel.actual_mfv_subpower_countermodel,
  actual_mfv_every_prime_nonproof.
- Full standard semantic root correctness and actual supplied array
  uniqueness: PaperIMFVStandardValue.standard_pos_mfv.
- Actual native quadratic standard solver: PaperIMFVNativeCode,
  NativeInit, NativeLoad, NativeGate, NativeFinish. NativeFinish proves
  exact elapsed a^2+8a+2, genuine least first terminal, inclusive clock
  (raw.length+2)^2, with raw length 3a+1, and correct literal root.
  native_clock_mfv and actual_mfv_independent close both signs.
- Exact literal ordinary and clock-free independence in all proper
  rational stages, entire anchored proper union, bare V0 and any
  derivability subtheory: PaperIMFVInterpreterTransfer.
- Additional (new, not in Rev941) literal fixed ordinary degree d≥2,
  e= numeral(d) as an explicit conjunct, is also unconditionally
  two-sided independent in those same theories, including quadratic:
  PaperIMFVFixedClock.fixed_mfv_every_prime_independent;
  PaperIMFVFixedHierarchy.

Important scope distinction: Rev941 displays the stronger internal
statement V0 ⊢ PosMFV(M_t)↔∃Z Pref_q(X,t,Z). Actual mechanized
independence uses the fully checked equivalence in the specific actual
named advice hull. This is sufficient for the theorem as stated and
uses actual syntax, not assumptions. The *stronger general bare V0
derivability in arbitrary models* is not separately closed. Do not say
every intermediate statement of the printed proof is formalized. If
needed, recast the proof as the exact actual-hull construction, or
mechanize the more general V0 equivalence separately. No new claim of
NC1/P separation, all intermediate theories, full TV0, or PV1.

## Other printed Paper I statements (current source inventory)

- thm:parity: main positive native TD/ordinary TDec nonproof is
  available (GuardedSubpowerScope.parity_terminal_nonproof and exact
  ordinary verifier transfer). This is nonproof of positive TD, not
  conventional negative P≠NP independence.
- thm:bridge, lem:switch and prop:pmm: genuine simultaneous hard model
  (PaperIHardOriginalTheory.actual_hard_original_subpower_model),
  exact original lower and bridge independence (PaperIFlagshipBridge,
  PaperIStandardNativeReduction.original_bridge_independent) and
  actual common switching (PaperIPMMCommonSwitching) are available;
  the P≠NP-only conditional standard connection to conventional
  complexity classes was independently being finalized by source350
  in C1065 (do not infer its outcome from my audit).
- lem:prefix, lem:appointments, prop:noclock: actual literal compiler,
  marked raw verifier and represented model appointment chain have
  checked their applications to actual theorem; unconditional exact
  ordinary clock-free UDec independence exists
  (PaperIOrdinaryUDecStandard.ordinary_UDec_independent_full_subpower).
  No assertion of standard polynomial-time SAT truth.
- thm:pow2: substantial full literal grammar work exists, not an
  untouched target. Actual closed N_total/N_fail/N_tree independent
  in V0/TV0 (GrammarClosed, GrammarClosedFail, GrammarClosedTree),
  canonical VPV N_term/source proofs (GrammarVPV...); verify exact
  all-four and PV1/fixed finite expansion scope before treating the
  complete printed theorem as closed. No claim that all canonical
  finite arithmetic levels follow automatically.
- thm:sparse: exact ordinary sparse native diagonal language R_s,
  all valid code/multiplier actual horizons A_J, genuine arithmetic-
  initial model with both fixed-exponent lower statements, and
  PV1/TV0/specified finite levels are not identified by any final
  matching Lean declaration in current inventory. Existing generic
  finite-horizon lemmas are not the actual proof. This is a large
  remaining printed theorem, adjacent to the user's target.
- thm:horizon: standard finite-error absorption checked in PaperI.lean.
  No exact final three-way iff for the specified elementary ambient
  expansion and actual length-initial cut class identified.
- thm:pump: standard CNF tree repetition and actual lower/grammar
  horizon modules exist. The printed internal unary EXP ↔ once-
  pumped/full pumping lemma with actual supplied-parse syntax in bare
  V0 not identified as complete. Do not count generic semantic
  visible_pump lemma as this reversal.
- thm:revdfa: PaperI.lean has semantic collision/splice/product
  skeletons. No final literal relational old-language N_fin↔PHP and
  W_fin↔W_L↔W_L^{2m}↔RUN↔SinglePATH theorem identified, nor resulting
  exact theory independence. This is a useful bounded finite
  target whose mathematical statement is precise.
- Companion prose statements (acyclic CFG→DFA, tower language DFA,
  etc.) should not automatically be counted as formalized by the
  grammar horizon theorem. They require literal automaton encodings
  and corresponding errors/retained runs.

This note is an audit of existing source and theorem declarations,
not a claim that any unchecked additional theorem is established.
