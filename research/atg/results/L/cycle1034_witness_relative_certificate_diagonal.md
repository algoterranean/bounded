# L1034 — Witness-relative uniform certification obstruction for local relative coatoms (including actual algebraic validity certificates)

Dependencies L902, L1022, L1025, L1032, L1033. This extends the L1032 uniform P-guard obstruction to a genuinely witness-dependent certificate family: even if resolving conditional coatom clauses are not directly uniform P guards in x, a single uniformly FP-evaluable certification/decoder family acquiring appropriate certificates from EVERY valid B witness on the hard region cannot cover the coatom clauses. The diagonal query is now an actual bounded existential SAT formula (not a fixed true/false raw output), allowing the predictor to read B witnesses without making them actual old parameters. The output keeps genuine native witness extraction, and the contradiction uses actual reductions and protected relative hardness. This is a new restriction on efficient algebraic certificate routes, not an unconditional no-coatom theorem. It leaves genuinely nonuniform guard degrees, nonuniform acquisition, and nonconstructive certificate existence from selected rather than every witness open.

## 1. Relative hardness along an actual full promise ultrafilter

Use L1025 conditional degree lattice on fixed ordinary c.e. domain D of actual old finite tuples x, full nonprincipal U with D∈U, |x|→∞. Fix actual ordinary FP native raw generators A(x), B(x) and suppose B<A in the local conditional degree order (A⇝_D B on a genuine old P guard, but A≰_D B). We consider B as a proposed relative coatom under A, with the actual below-A queries

    F_i = native disjunction D_native(G_i,A)    (degree G_i∧A),

where G_i enumerates all fixed ordinary clocked FP raw generators. Correct lower clause is F_i≤B, upper clause A≤B∨F_i, as L1032.

For one version of the theorem assume strong actual U-relative B-hardness:

    for every fixed actual ordinary FP t(x,w),
    {x : ∃ valid B witness w with ¬V(A(x),t(x,w))} ∈ U.             (H)

This is not automatic from nonreduction A≰_D B for an arbitrary prechosen full U; nonreduction is a P-type property, while (H) is an actual ambient NP event per t. But (H) is NECESSARY if a genuine extension adjoining one B witness preserves FULL original U and A hard: its current valid B witness defeats each represented t U*-largely, hence actual existential failure event is old U-large by full projection. The same observation applies to every fixed portfolio simultaneously, with one actual current witness. In L1025 promise-only extension where full original U was not fixed, projecting the actual extended U* to x gives some full U satisfying (H), still D-large and same old P-type. With B↛_D A, such an extension always exists conditionally preserving D and A hardness. Thus a full U satisfying (H) can be chosen on that old P-type, though other U choices may not share it. We use (H) in the formulation allowing success on an ambient U-large region only; a stronger actual P-guard success premise below eliminates need for (H).

If B is fixed true, (H) follows directly from internal A-hardness as in L902. No standard P≠NP implication of relative hardness for arbitrary B is asserted.

## 2. Uniform witness-relative gate/certificate family

Fix a single actual FP predicate

    gamma(j,x,w) ∈ {0,1},

uniform in literal descriptor j, old parameter x and actual source B-witness word w, with one fixed ordinary polynomial bound on their combined literal sizes. It can be e.g.

    gamma(j,x,w) = Check(j,x,w, Decode(j,x,w))

where Decode is uniform FP acquisition of a literal certificate and Check a uniform FP certificate verifier. The certificate could be an actual sparse polynomial identity, sorted tensor normal form, proof of a verifier implication, etc. There is no semantic check for validity of a reduction hidden in gamma. Its output is merely an actual candidate gate.

Enumerate tagged candidates (i,j,t,side), with actual clocked FP transform t (degrees may vary arbitrarily across candidate records). Lower candidate is called **valid on its witness gate** iff for ALL ACTUAL x,w,

    x∈D ∧ V(B(x),w) ∧ gamma(j,x,w)
          ⇒ V(F_i(x), t(x,w)).

Upper candidate is valid on gate iff for ALL ACTUAL x,w,v,

    x∈D ∧ V(B(x),w) ∧ gamma(j,x,w) ∧ V(F_i(x),v)
          ⇒ V(A(x), t(x,w,v)).

These are actual standard witness-preserving implications; upper uses genuine B,F input pair, equivalent via actual join injection/extraction. A candidate may succeed on some B witnesses and fail to even have its gate accept on others. Validity on a per-witness gate is weaker than the certificate itself proving a universal implication on all B witnesses. Invalidity is still c.e. via fixed D enumeration and actual finite witnesses/computations with gamma accepting and target verification failing. We do not claim the gate evaluator decides implication validity.

Suppose B is a local conditional coatom below A (so for every i exactly one ordinary local resolving clause holds, with some genuine old P guard and actual transform). We examine this proposed **uniform witness-certificate coverage** of the true clauses:

    For each fixed i there is at least one fixed valid tagged candidate
    of its TRUE coatom side, such that on a U-large region of actual x,
    gamma(j_i,x,w)=true for EVERY actual valid B witness w.

The candidate descriptors and degree of each transformer may be completely nonuniform per i. The candidate guard itself can read w, so this is not the L1032 premise of a uniformly P-evaluable guard in x. The only shared computational resource is the fixed polynomial evaluation of gamma (and decoder, if factored). The U-large simultaneous gate success is stronger than existence of one acceptable certificate for each x or success on one chosen B witness. This distinction is central.

**Theorem:** such uniform witness-certificate coverage and (H) are incompatible. If instead each correct candidate's simultaneous gate success holds for ALL actual x∈D on a genuine true old P guard, coverage is incompatible with A≰_D B directly; no (H) needed in the latter version. Thus the obstruction includes both an ambient relative-hardness route and a genuine local guard route.

## 3. Uniform actual predictor conditioned on a B witness

Use the fixed enumeration of tagged candidates and actual c.e. invalidity learner above. On actual (i,x,w_B) simulate the first n=|x| steps of this single effective learner (honest bounded simulation, not waiting for validity decisions), and a fair candidate descriptor enumerator for n steps; retain complete records and actual blacklist flags. Among candidate records for i not flagged, choose least ordinal whose actual gamma(j,x,w_B) accepts; return side and selected record, with deterministic default if none. The whole predictor p(i,x,w_B) is genuine ordinary uniform FP in combined input size. Number and total code length of candidate records polynomial in simulation budget, gamma uniform FP, bounded simulation overhead fixed polynomial. We do not execute arbitrary t in the predictor itself, and actual arbitrary-degree F_i, A, B computations are only performed inside bounded learner simulation/checking.

For fixed i, let r be its valid correct-side candidate with simultaneous gate success along U. At sufficiently large actual x the candidate r is present and never flagged; all invalid candidates of ordinal≤r have eventually been flagged. On the U-large x where EVERY B witness passes r, the predictor selects some ordinal≤r, valid on its own gate, for EVERY actual B witness. Unlike L1032, opposing-side gates may accept for some witnesses, and need not be excluded U-largely: an opposing certificate may genuinely reveal information on that particular B witness. We deliberately do NOT infer predictor returns a single side uniformly across w. We only infer that for every w_ B at those x, it has a selected **valid** candidate from a finite ordinary list. Since finite, executing any selected actual t later by dispatch on its descriptor ordinal is an ordinary fixed FP computation (maximum of finitely many clocks), with arbitrary default if an ordinal outside list appears. This later dispatch may use a degree depending on fixed i; it is NOT included in the uniform predicate p's runtime.

For the P-guard version, the same statement holds for all sufficiently long x∈D on the correct candidate's genuine old S_i guard, across every valid B witness. This gives the stronger standard-global implication on a true guard needed at the end.

## 4. Genuine self-indexed existential generator

We use ordinary unrestricted Kleene recursion theorem followed by a genuine fixed polynomial clock wrapper (L1032 §§2,5); no assumed recursion theorem on a numbering of total FP programs.

For proposed actual generator index i construct the literal native bounded Cook–Levin formula

    H_i(x) := ∃w [ V(B(x),w) ∧ p(i,x,w) selects an UPPER candidate ].

This is a fixed actual FP local verifier in combined input size (and witness length polynomial in x for fixed B). Predictor uniform polynomial, B fixed ordinary FP, literal polynomial-size Cook–Levin compiler with actual dense variable names/state/time data. Uniform in literal fixed i descriptor, polynomial bound degree may be chosen independent of its value (input size includes |i|). Genuine verifying H_i word extracts actual valid B witness w and checked predictor upper selection. Conversely any such actual w yields literal genuine H_i verifying word by the actual deterministic computation injection; no oracle or compressed unchecked trace.

Take an ordinary program q whose output on x is H_{wrap(q)}(x), via ordinary recursion theorem with effective wrapper index computation. Here wrap(q) is the actual descriptor of a fixed polynomial-clocked generator which simulates q(x) for (|x|+2)^d virtual steps using ordinary bounded interpreter, returning its genuine raw output if finished and a fixed contradictory default otherwise. Choose a fixed d strictly larger than the polynomial growth of the actual uniform compiler/predictor procedure (for fixed self index, B-bound and simulation overhead); index self-computation is fixed ordinary constant runtime independent x for fixed q even if large. Ordinary recursion theorem on unrestricted q gives the self-index relation. Thus e=wrap(q) is an actual fixed ordinary FP generator and, for ALL sufficiently long x,

    G_e(x)=H_e(x)     exactly as actual raw marked CNF.

The chosen upper predicate and actual compiler execution are not circular semantic SAT decisions; predictor only simulates bounded ordinary steps of a learner which may itself simulate arbitrary clocked programs (including the wrapper), always as finite configuration-step simulation. All literal lengths and histories charged by the genuine bounded compiler. The wrapper returns default on short/time-limited exceptions; the equality with H_e holds on a genuine cofinite P guard. The actual below-A coatom test query is now

    F_e(x)=native disjunction D_native(G_e(x), A(x)),

so for sufficiently long actual x it has a real A branch or a real H_e branch with actual extracted B witness and upper selection. This differs from L1032's raw true/false self-prediction because predictor reads a B witness unknown from x; using an actual bounded existential query makes it legal.

## 5. Diagonal contradiction by actual witness transformations

Apply the postulated uniform witness-certificate coverage to THIS fixed index e. Let c=(e,j,t,side) be its valid correct-side record, with ordinal r and simultaneous gate success U-largely (or on old P guard). Intersect its U-large region with sufficiently long lengths so every selected record ordinal≤r is valid, and actual raw G_e=H_e holds. Also retain D∈U. Fix this finite r and actual c. For EVERY actual valid B witness w on this region we will give one fixed ordinary FP computation of an A witness. We never assume actual certificate/gate truth outside this region.

### Case L: the correct record is lower

Its gamma accepts on this actual w, so its true witnessed implication produces actual F_e verifying word v. Decode the real disjunction branch.
* If A branch, actual witness extraction directly gives A.
* If H_e branch, actual witness extractor gives w' verifying B and an actual upper-selected predictor record from p(e,x,w'). This selection is at ordinal≤r and valid (since assumptions hold for EVERY B witness at same x, not just original w). Recompute or read its genuine gamma acceptance. Invoke that candidate's ordinary upper transform on the real B witness w' and the actual F_e witness v (which also validates as F_e independently of which B witness is supplied). The valid witness-relative implication gives A.

No need to infer the upper record's gate accepts on original w; use the genuinely extracted w'. No need to apply the lower candidate again.

### Case U: the correct record is upper

For the actual original B witness w compute p(e,x,w), whose selected candidate is valid at that same witness, ordinal≤r.
* If predictor upper, inject actual valid H_e witness from w and its genuine checked predictor computation, hence inject F_e witness v via the real H_e branch.
* If predictor lower, its valid lower transform at same w supplies genuine F_e witness v.

The fixed correct U record has gamma accepting original w. Apply its actual upper transform to w,v to produce A. No hidden simulated t beyond a supplied genuine candidate; finite ordinal dispatch is actual ordinary polynomial time.

In either case a fixed ordinary FP routine (depending on e,r and the fixed correct candidate) succeeds for EVERY genuine B witness at all x in the described U-large region. Actual implementation evaluates predicate/selector/local checks and defaults on malformed data or out-of-list selected ordinal; invokes only finitely many fixed program descriptions; Cook–Levin extraction/injection true polynomial bound for fixed e. Therefore the actual NP failure event of this one routine is disjoint from that U-large region, contradicting (H). In the P-guard version the successful region contains all promised x on S_i intersected with a fixed cofinite P guard (validity and absence of finite invalid ordinal are standard, correct gate universally true on S_i by assumption); hence the same fixed routine gives actual B⇝_D A on a true old P guard, direct contradiction to relative hardness without assuming (H).

This is a witness-relative diagonal: unlike L1032 no need predictor side be U-uniform, nor assume a single current B witness or global uniqueness of cores. Opposite valid predictions are allowed, but actual witness extraction transports the alternate B witness and validates its implication. The “for every B witness” coverage is exactly what allows using that alternate witness's predictor bound. If only some B witness can acquire a certificate, the H_e branch may present another witness outside the covered subset and predictor could select a higher invalid or missing record; no such stronger theorem claimed. Similarly no contradiction if certificate existence is uncomputable to find, decoder degree varies without fixed uniform bound, or simultaneous acceptance is absent on hard regions. In particular the L1033 nonuniform dense-open P-type route remains possible in principle.

## 6. Real algebraic interpretation and exact missing assumptions

The gamma gate can use actual sparse Nullstellensatz certificates for a chosen transform's Boolean failure circuit (L1033 §4a). For example fix a candidate descriptor including a literal polynomial-size compiler for its own local failure circuit, plus a certificate decoder indexed by j. A correct certificate supplies 1=Σ q_l p_l over F₂ with genuine Boolean equations (or another actual sound FP-verifiable local certificate); identity checking on literal polynomials is uniform FP in supplied certificate size and circuit description. To fit THIS theorem's hypothesis one additionally requires ONE fixed uniform FP gate evaluation/acquisition rule in (j,x,w_B), covering the actual circuit-generation and proof-decoder costs, not merely uniform proof verification GIVEN a potentially enormous formula and certificate. If fixed candidate's failure circuits have arbitrary different construction exponents, or decoded certificates require arbitrary different polynomial exponents, the uniform gamma premise can fail just as in L1032. If the sound algebraic certificate certifies validity on all source witnesses, that certainly implies the weaker per-B-witness validity used here. Conversely the theorem does not demand the stronger certificate interpretation.

Thus a coatom proof via reasonably uniform algebraic validity proof acquisition from the existing source B information would not be sufficient: when such acquisition succeeds on EVERY B witness over the hard region, witness-relative self-reference defeats it. To progress one may need certificates whose actual acquisition needs genuinely new information, or very nonuniform degrees/programs, or a localized certificate available only for a specific auxiliary choice rather than all B witnesses. A mere NP existential size bound for proofs, such as L1033 §4a's hard-subset property, is not ruled out, because it does not give the uniform FP decoder used by the predictor. Fixed field computations, factor normalization, and generic algebraic identity correctness do not remove this acquisition gap.

This is a **necessary obstruction to a broad attempted certification route**, not a proof of local coatom existence or nonexistence in general, nor conventional P≠NP-only independence. It also does not refute a total negative checker whose certificates are only internally compatible and not derived from a local coatom. All maps, nested formulas, and finite learner failures are actual native witness transformations; no oracle, fake execution history or semantic witness access.

## 7. Stronger finite certificate cover, with explicit A-recovery fallback

The proof in fact does not require an actual coatom premise separately: it suffices that for EVERY generator i one can choose a fixed side and candidates with actual witness-relative validity and the stated uniform coverage of B witnesses. If coatom supplies such a cover, its true side is of course the chosen one. The contradiction already comes from the candidate implications and the hard A, not from any appeal to abstract maximality.

Nor must the correct coverage come from a single fixed gate. For each i allow an arbitrary ORDINARY FINITE list of actual valid candidates of its chosen side (the list and choice may be noncomputable in i), together with an ordinary finite list of actual FP fallback routines e_k(x,w_B). Require on one U-large actual region that for EVERY genuine B witness at x, either at least one chosen same-side gate accepts or at least one fallback returns a genuinely verified A witness. For the P-guard version require the same actual coverage for all x∈D on a true old P guard. The fixed finite fallback list may have arbitrary individual polynomial degrees; no promise of uniform generation across indices. This captures certificate acquisition that succeeds on the genuinely difficult B witnesses but may fail for an easy witness from which one can recover A directly.

Use the same uniform predictor (unmodified, unaware of the chosen portfolio) and same self-index e. Fix the finite e portfolio and let r bound the ordinals of its correct candidates. Define one actual FP A-solving routine after e as follows. First try the fixed fallback portfolio on its given actual B witness and verify actual A output; if successful stop. Otherwise a correct gate accepts, so predictor is bounded by r and selected candidate valid on the actual witness at all sufficiently long promised region x. If chosen side lower, find an accepting correct lower candidate by testing its finite gates, run its actual transform on the given witness, decode F_e. An A branch solves immediately; an H_e branch extracts w'_B with predictor upper. First test fallback portfolio on w'_B. If no A success, correct coverage again bounds predictor ordinal at w'_B by r, so its selected actual upper candidate is valid and solves A from w'_B and the same F_e witness. If side upper, the predictor upper produces actual H_e witness from original w, predictor lower gives F_e via selected valid transform; choose any accepting correct upper candidate on original w and invoke it with this F_e witness. Every step is checking an actual finite list, dispatch to finitely many ordinary fixed FP routines, or actual native witness extraction/injection. It yields actual A for EVERY B witness on the covered large region; contradiction exactly as before. Thus finite covers and explicit A-success exceptions do not evade the obstruction. Infinite or nonuniformly evaluable certificate sets, or success only on selected hard-core witnesses not fitting this all-source-or-fallback condition, are outside the statement.

The self-indexed e is built from the ordinary fixed A,B,D and uniform gamma evaluator alone, not from U or the existence of any correct portfolio. Consequently this same e defeats every finite single-side valid gate/fallback portfolio with the advertised all-source coverage on ANY strong B-hard ambient U or local hard type with actual universal P-guard coverage. For each fixed common evaluation clock, an actual effectively constructed diagonal generator witnesses the resulting resource barrier, as in L1033's deterministic guard special case.

**Conditional Lean pass.** [formalization/WitnessGateDiagonal.lean](../../formalization/WitnessGateDiagonal.lean) compiles with pinned Lean 4.26.0. lowerCase, upperCase, lowerSolvesAll, upperSolvesAll all report no axioms. It verifies the abstract actual-witness branch composition, explicitly retaining the B core/upper transform decoded from the F witness and supplying the same F word to that transform. It does not formalize the recursion theorem, bounded predictor, actual compiler, U or existence of uniform candidate coverage.
