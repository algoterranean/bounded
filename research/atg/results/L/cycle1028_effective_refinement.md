# L1028 — Effective hard-promise refinement dichotomy, uniform strict intermediate degrees, and the strategy effectivity gap

Dependencies L902, L1022, L1025. The new rigorous result is an effective refinement dichotomy for conditional witness degrees: for any candidate below a hard anchor, either a single c.e. hard subpromise resolves the desired relative-coatom clause, OR one can construct a recursive sparse hard subpromise on which an actual strict intermediate degree survives in EVERY nonprincipal conditional hull (not just one ultrafilter). This is a pointwise eventual counterexample theorem for actual native witness transforms. Conversely an effective sequence of resolving hard refinements would yield a single recursive hard promise realizing every clause by a genuine sparse diagonal. No existence of the needed effective resolving strategy, or unconditional coatom, is asserted. This separates two remaining obstacles: robust incomparability on hard subpromises, and non-effectivity of selecting a coherent sequence of hard refinements.

## 1. Actual hard promises relative to a witness relation

Fix standard actual old FP generators A(x), B(x), F(x) of native marked CNFs on raw finite tuple x of genuine literal length n. Let D be an ordinary c.e. standard set of x, on which A is genuinely satisfiable. Suppose the genuine actual ordinary reductions A⇝B and A⇝F hold on D, with fixed FP transforms (they may be conditional on D and no other guard; any genuine common P guard can be intersected into D). Thus B and F genuinely satisfiable on D as well. Order is L1025 conditional witness degree: B≤A, F≤A.

Say D is **A-hard relative to B** if there is NO fixed actual ordinary FP t(x,w_B) that verifies A on every actual x∈D and every actual verifying B assignment w_B. For the target B=ordinary fixed true, with its empty canonical witness (or actual fixed empty-true injection), this is plain A-search hardness of the promise. This is a global standard promise-relative condition, not yet a choice of U. We do not assume it follows for arbitrary B from P≠NP; it does for fixed true B, D=SAT(x), A=x via the ordinary checked solver argument.

Equivalently for every finite portfolio of actual FP candidate transforms, on arbitrarily long actual x∈D there is ONE actual verifying word w_B for which ALL transforms fail to verify A. Indeed if all B witnesses on all but finitely short x∈D receive an A witness from some routine of that finite portfolio, try each answer and verify, hardwire actual A witness for the finitely many remaining x in D (D⊆SAT(A)), giving one genuine FP universal B→A transform on D, contradiction. Conversely a single working transform defeats this property. This is stronger than merely each candidate failing for some possibly different B witness, and the same-input, same-witness formulation is essential.

Call a subdomain E⊆D B-easy if a single such transform works on all actual valid B witnesses at all x∈E. No requirement FP membership test for E. A FINITE union of B-easy sets is B-easy: run the finitely many corresponding actual transforms on same actual (x,w_B), test V(A,.) and output first genuine success. No need to know which E contains x. Finite sets B-easy by literal A witness table. In proofs below we use existence of these ordinary transforms only to show search termination, never assume they are supplied to an algorithm.

## 2. Uniformly decidable *refinement tests*, not P guards

For each actual fixed FP candidate h(x,w_B), define ordinary actual finite predicate

    P_h(x): for EVERY actual valid B witness w_B,
             V(F(x),h(x,w_B)).

For each actual fixed FP t(x,w_B,w_F), define

    Q_t(x): for EVERY actual pair of valid B,F witnesses,
             V(A(x),t(x,w_B,w_F)).

These predicates are uniformly decidable given x and genuinely clocked program descriptors: brute-force the finite literal dense witness spaces for the fixed actual native generators; run actual local verifier, actual fixed clocked transform on each valid witness/pair and test. The time may be exponential or worse in the literal size; this is a standard recursive test, NOT a polynomial-time guard, and we never invoke it at runtime of an FP reduction. x in D may be slow c.e.; intersections of D with each actual decidable test are c.e. The usual degree join B∨F (actual native conjunction) has genuine FP extraction/injection of witness pairs, so t on pairs is exactly the relevant degree reduction, not a weaker semantic existence transformation.

If D_h = D∩P_h is A-hard relative B for some h, restrict to this c.e. hard promise. The given h is globally valid B⇝_{D_h}F, hence F≤B, resolving this candidate's relative-coatom clause. No P test of D_h assumed: the actual L1025 negative checker can condition admissibility on this fixed c.e. domain by enumeration and honest bounded blacklist.

If D_t = D∩Q_t is A-hard relative B for some t, restrict to this c.e. hard promise. The given t yields genuine B∨F⇝_{D_t}A, resolving the other relative-coatom clause.

Both alternatives preserve the original actual reductions A⇝B,F (narrowing the promise only weakens universal implications), genuine A-positive domain, and standard hard-transform property for B. If one alternative holds for this candidate, we do NOT claim no other candidate could fail later, or that the choice of hard alternative is computable.

## 3. If neither refinement exists, a recursive robust intermediate-degree subpromise

**Theorem.** Assume D is A-hard relative B and that NEITHER kind of test subdomain in §2 is A-hard, for ANY actual fixed FP descriptor h,t. Then there exists an ordinary recursive sparse infinite D'⊆D such that for EVERY nonprincipal full U supported on D', in its conditional degree lattice (promise D') one has the strict chain

    B < B∨F < A.

Moreover the actual failures are pointwise eventual, independent of U: every fixed proposed B→F transform fails its witness implication on ALL sufficiently long x∈D'; every fixed proposed B∨F→A transform also fails its implication on ALL sufficiently long x∈D'. The anchor is genuinely A-hard even after adjoining a suitable actual B witness (precise existential hard-profile choice below). This is not just global nonreduction on D or a single diagonal exceptional input.

**Proof.** Fix ordinary clocked enumerations h_1,h_2,… of all FP B→F candidates, t_1,t_2,… of all FP B,F→A candidates, and u_1,u_2,… of all FP A-from-B candidates. Enumerating all clocked programs and allowing default behavior is exactly L902 convention. By hypothesis every D∩P_hi and D∩Q_ti is B-easy.

Construct effectively an increasing sequence x_s of strictly increasing actual literal lengths as follows. At stage s search the c.e. enumeration of D for an x longer than all prior chosen inputs, satisfying the following fixed finite decidable tests:

    ¬P_hi(x) and ¬Q_ti(x)     for every i≤s;
    ∃actual valid B witness w:
       ∧_(i≤s) ¬V(A(x),u_i(x,w)).

The tests in the first line are exact finite exhaustive local checks. The last search is also exact finite exhaustive over the actual bounded B witness space; the same w must fail all s routines. Use dovetailing if convenient; every individual x finishes these finite tests.

A suitable x MUST exist arbitrarily long. Otherwise, on all sufficiently long x∈D either x lies in at least one of the finitely many test subdomains (their finite union B-easy), or every valid B witness admits a genuine A witness from the finite listed u_i (that complementary set B-easy by tested portfolio). Hardwire the finite shorter actual A-positive exceptions. Combining these finitely many B-easy sets would make D B-easy, contradiction. Thus the actual effective search terminates at each stage. No knowledge of the B-easy solvers, no oracle for promise hardness, no semantic test of which alternative is easy is required in this construction; those existences are only the mathematical termination argument.

Let D'={x_s:s≥1}. Because x_s are computably selected with strictly increasing lengths and unbounded sequence, D' is genuinely recursive: on given x generate sequence until some |x_s|≥|x|, check equality. This may be enormously slow; promise D' need only be c.e. for L1025. D' is infinite and sparse (at most one word of each length). For each fixed h_i,t_i, every s≥i violates its actual implication. For each finite u portfolio, every sufficiently late stage also has one actual B witness where all fail. Hence D' is still A-hard relative B, A and B,F remain genuinely satisfiable there.

Let U be ANY nonprincipal full ultrafilter on D' (viewed as a full U on all raw x with D' U-large), and use the standard conditional degree lattice over x with promise D'. Any actual P guard in its P-type is U-large, so intersects D' at arbitrarily late stages. For any proposed actual h, its implication B⇝F fails at all sufficiently late D' inputs for some genuine B witness, including an actual x in that guard. Thus F≰_{D'}B even allowing the guard. Similarly A≰_{D'}B∨F, by the actual pair counterexample and actual native join injection; a failed pair-transform may be obtained from any proposed native formula-word transform by composing actual pair injection. But B≤B∨F and B∨F≤A by the original real reductions; if B∨F≤B then F≤B contradiction. Hence strict chain as claimed. This uses no semantic transfer of non-P truth into a guard: the reduction's claimed globally valid implication on promise D' is refuted by an actual finite test witness inside the alleged true P guard.

The final same-witness failure criterion also ensures for this D' a genuinely ambient-positive, internally A-hard bounded extension over one actual B witness exists: for each finite portfolio of FP routines of (x,w_B), all sufficiently late x_s admit a single actual B witness defeating that portfolio. Choose a nonprincipal ultrafilter on those actual pairs (x,w_B) satisfying all fixed solver failures and D'-large and A-positive. More strongly for any fixed old U on D', finite intersection with each original P guard (or any full U subset of x) works because late stages have such a witness for EVERY long x_s; hence can preserve full U in this particular B extension if desired. This is an existential actual hard B-witness choice, not a claim that all choices of B witness are hard.

## 4. Interpretation and sharp limitations

The result is a true hard-promise refinement dichotomy at each candidate F:
1. an effective c.e. hard subpromise makes F≤B, or
2. an effective c.e. hard subpromise makes A≤B∨F, or
3. if both are impossible, a recursive sparse hard subpromise forces a genuine strictly intermediate degree B∨F at every nonprincipal conditional P-type on it.

This identifies a concrete robust obstruction to B being a relative coatom even after c.e. promise thinning. In the third case one cannot fix the coatom clause by choosing a clever different ultrafilter/P guard on D'. In fact every infinite subpromise of D' preserves pointwise eventual failures (whether or not such subpromise is c.e.), so this particular F remains an obstruction thereafter. The conclusion concerns the given A,B,F; another B or another original hard profile may succeed. We do not show that case (3) actually occurs for standard SAT under P≠NP, nor that cases (1)/(2) always occur. Unlike standard Ladner delayed diagonalization of languages, the actual order here has witness transformations with arbitrary old P guards and an external promised domain. Our strictness is pointwise failure on late inputs and so survives every such guard; ordinary globally NP-intermediate languages or P-decidable splitting by input lengths would not by themselves give this local strictness. Classical context: Ladner, [On the structure of polynomial time reducibility](https://doi.org/10.1145/321864.321877), JACM 22 (1975), 155–171. We do not import classical ordinary many-one density into this conditional witness lattice.

For B=fixed true, the same theorem reads: for any old generated key F on an A-hard c.e. promise, either restrict to an A-hard subset where F has one actual FP witness routine, or restrict to an A-hard subset where F⇝_promise A, or produce a recursive promise with F genuinely hard and not conditionally reducible to A in the desired direction. In the third case F is genuinely satisfiable on every chosen late input (otherwise Q_t would hold vacuously and could not be avoided), so the obstruction is not a degenerate ambient-negative formula.

## 5. A genuine effective-sequence sufficient theorem, with exact remaining effectivity gap

There is a useful converse to the robust obstruction: if one can resolve ALL candidate coatom clauses along an actual computable sequence of hard refinements, a single recursive promise suffices. This is not merely a countably generated parameter union.

Start with c.e. B-hard D_0⊆SAT(A), with actual A⇝B on it. Fix an effective enumeration G_1,G_2,… of all ordinary FP native raw generators from the same input x, including all actual represented output functions of a prospective finite old hull. For every i use the actual native disjunction F_i=G_i∧_deg A; it lies below A globally by actual selector injection, so there is no need to effectively recognize membership in the cone ↓A (a possibly nondecidable reduction condition).

**Hypothesis:** there is an ordinary computable sequence of actual clocked descriptor choices, one h_i or t_i per i, such that the nested c.e. domains D_i defined recursively as
- D_i=D_(i−1)∩P_(h_i) for lower choice with F_i,
- D_i=D_(i−1)∩Q_(t_i) for upper choice with F_i,

are ALL A-hard relative B. The tests here use the fixed A,B and actual F_i as in §2. “Computable sequence” does not mean a bounded polynomial clock uniformly across i; its slow computation only selects the external c.e. promise. It is NOT asserted from existence of individually resolving hard alternatives.

Construct a single ordinary recursive promise D*={x_s} by selecting increasing-length x_s∈D_s for which one actual valid B witness defeats the first s actual A-from-B routines. This effective search terminates by the assumed B-hardness of D_s, using c.e. D_s and the exact finite local checks. Membership in D* is recursive by increasing lengths, even though searches can be arbitrarily slow. Original A⇝B still holds, and A relative B hard on D* by the same-witness portfolio failures. For each fixed i, ALL s≥i have x_s∈D_i, so the selected h_i or t_i is a genuine conditional reduction on D* except for finitely many earlier literal inputs. Exclude these by an actual P guard on length (each i separately). Therefore in every nonprincipal P-type on D*, for every G_i and its actual meet F_i=G_i∧A, either F_i≤B or A≤B∨F_i. In particular for every degree d≤A, choose G_i representing d; d∧A≡d by real native witness maps on the true conditional guard. Thus B is a coatom of the interval ↓A in this actual conditional lattice (B<A by hard failures). No uniform compilation of the generators at polynomial scale is needed: each old condition is evaluated by its own fixed actual clock; the promise construction is an external recursive process.

If original B is fixed true, the same premise yields old anchor cofinality directly: for each G_i, F_i=G_i∧A either below true (then actual represented F_i witness and protected A give G_i positive) or A≤F_i (hence G_i⇝A). Choose any nonprincipal U on D*, A hard as above; L1025's compatible checker then yields genuine finite-parameter TotalDec in OLD hull over x. This gives a clear sufficient condition on a single ordinary recursive domain construction (not an infinite witness list).

For nontrivial B coatom this sufficient sequence solves ONLY the coatom premise. To get genuine finite model via L1022/L1025 still require actual bounded-core relation generating b=B∧A (here B≤A so b=B), with outside collision or relative packing cutoff; those premises must survive D* or be independently provided on it. A fixed global finite normalized bound on D_0 survives narrowing, as do any actual standard relations; no automatic preservation of an outside ideal condition under promise narrowing is asserted.

**The effectivity gap is real.** Even if one could assert semantically that for every step at least one hard refinement in §2 exists, this by itself supplies an external sequence of choices, not an effective one. With clocked program enumeration, actual finite conditional failure tests are decidable by witness exhaustion, but B-hardness of a c.e. promise has an arithmetical ∀routine ∃finite-counterexample condition (c.e. witnesses of D-membership and actual failed output): a Pi^0_2 property in the ordinary indices. We have no computable choice of a hard test-subdomain merely from its existence. One must not encode an arbitrary noncomputable infinite branch as if it were the fixed c.e. promise; L1025's blacklisting validity uses its actual enumerator. Nor does a finite string carrying longer-and-longer choice labels automatically fix this: when labels become input parameters, the FP generators may inspect the ENTIRE label, and the refinements computed for a shorter partial label need not hold at the extended actual input. The above genuine D* construction works exactly with one computable sequence evaluating all generators on the SAME raw input x, no extra label parameter.

This leaves two precise research tasks: prove the resolving alternative always available for a chosen anchor/B (excluding or bypassing the robust strict intermediate branch), and provide an effective coherent selection or a different actual c.e. promise construction. Neither follows here from P≠NP. Conversely the strong intermediate-degree branch, if exhibited, obstructs the particular relative coatom across every further promise narrowing of that recursive D'. No ordinary P≠NP-only TotalDec claim.

**Subsequent correction/refinement (L1032).** The sufficient effective-sequence premise of §5 is not just unproved: it is impossible on a hard promise with this exhaustive generator enumeration. See [L1032](cycle1032_effectivity_diagonal.md), which uses ordinary-program recursion theorem plus a genuinely clocked raw-output wrapper to contradict even a limit-computable side sequence. The hard-subpromise dichotomy (§§1–4) remains valid; §5 is a conditional implication with an antecedent now shown unavailable. L1032 separately gives a strong obstruction to uniformly FP-evaluable old guard covers of local coatoms.
