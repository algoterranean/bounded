# G2540 — actual PA positive-consistency criterion via local bounded witness information

## Main result and priority

The previous PA finite indicators (G2500) demanded that the **same** candidate machine e,d≤a decide every SAT input through the largest arithmetic grade. A genuinely different positive route is to require only **pointwise finite-menu witness retrieval**: for each satisfiable input, some short program from one fixed finite internal advice budget outputs a checked witness, possibly on a padded representation of that formula. The program, its degree, and the padding amount may depend on the individual input; no single program must decide an entire prefix or even reject unsatisfiable inputs correctly. A single PA-internal paid portfolio then makes this a conventional P=NP witness.

This yields an exact equivalent finite-indicator criterion for **actual ordinary D** over bare PA (and the true-Π1 variant), with local bounded witness information as the condition to attack via ATA, rather than a common decision-prefix solver. It does not use any artificial proof guard. It is a concrete weakening of the finite-stage *implementation demand* at a given cap, not a proof that the all-k consistency assumption is strictly weaker than G2500 (they are equivalent by the criterion). No standard complexity assumption has yet been shown to give the required local weak consistency. In particular bare P≠NP, ordinary OWFs, PH noncollapse, old BRCP or previous local ATA certificates do not imply it.

Seventeen Lean theorem declarations, fifteen printed axiom reports, all standard axioms only, verify actual original raw duplicate-padding, finite menu acceptance/witness soundness and numeric paid resource bounds. Full new ordinary portfolio code and PA object-theory arithmetization are external mathematical arguments, not entirely kernel verified. L2533 arbitrary-model equivalence to original native terminal semantics and L2541 actual clock-only PR comparison are separate; full arbitrary-PA historical BinaryTDec-to-independent ordinary arithmetization remains unfinished. We do not silently substitute conventional standard equivalence for this internal bridge.

## 1. Concrete pointwise condition

Use ordinary PA arithmetic language, conventional ordinary D=there is a valid deterministic polynomial-clock SAT decider, actual original raw marked unary-name CNF grammar of PaperII.lean (or a PA-verifiably equivalent ordinary SAT machine language), original raw marked witness verifier. The SAT predicate is evaluated by primitive-recursive finite search even though it is not assumed P-time. Malformed raw strings are rejected by the original parser.

Fix positive budget a. A candidate is a legal ordinary deterministic **search** program e of numerical code at most 2^a (so at most a+1 description bits) and positive degree d≤a. Its actual paid run on raw formula z simulates until halting or timeout at (rawLength(z)+2)^d; take its literal raw output, with fixed rejecting dummy on illegal code, timeout or malformed output. We never assume this program is correct on any other input. Verify any returned marked assignment independently using the original checker.

Use actual padding Pad(F,t) for legal F=encodeCNF(f): repeat its entire list of clauses t+1 times, with **one** final formula marker (not concatenation of marked formulas with intermediate markers). This is a concrete variant of a source-preserving representation. Lean proves the width unchanged, every dense assignment verifies Pad iff it verifies F (same exact bits/marker), and

    |Pad(F,t)| = (t+1)|F| - t ≤ (t+1)|F|.

Empty CNF remains identical, no special witness extension. Invalid input handled by parser before using padding. This is actual raw syntax/semantics, not mere standard satisfiability equivalence. More sophisticated witness-preserving or verified-original representation variants can be substituted if their output and computation are similarly paid.

For each legal F of length n define the finite Boolean condition M_a(F):

    if SAT(F), then ∃ t≤(n+2)^a, ∃ legal e≤2^a, ∃1≤d≤a,
    verify(Pad(F,t), run(e,d,Pad(F,t))) = true.

For unsatisfiable/malformed F impose no positive requirement. All checks are actual primitive recursive: evaluate SAT by bounded assignment enumeration, bounded loops over e,d,t, compute pad and simulate actual clocked search, check witness. This predicate is PR even if astronomically expensive. There is no oracle for unbounded statement truth, no nonstandard proof code treated as sound.

Interpretation: each input may have a small, instance-specific, time-restricted *description* of a satisfying witness, conditional on the formula and a bounded padding variant. A universal program decoder could represent this as bounded conditional algorithmic witness information, ≤a+1 program bits plus a bounded degree, instead of numeric code convention. Unbounded Kolmogorov complexity is irrelevant (there is always a short unbounded brute-force SAT finder); the **paid runtime and uniform finite cap** are essential.

## 2. One actual paid portfolio from any such internal menu

Given a, construct a fixed ordinary search/decision machine U_a. On input F, reject malformed input, otherwise enumerate all t≤(n+2)^a, e≤2^a and 1≤d≤a. For each, construct actual repeated-clause Pad, simulate ordinary e to its paid clock, take proposed marked assignment and independently verify against **original** F. Return YES at first valid witness; if no success, NO. This direct verification ensures no false YES, even if many candidates lie or timeout. If M_a(F) holds then some candidate returns a verifying padded assignment; actual padding equivalence says the same assignment passes original verifier. Thus U_a correct whenever M_a(F) holds, with no correctness premise for unsatisfiable F. The Lean theorem menu_exact establishes the finite existence/actual verifier equivalence, with menu_sound guaranteeing original witness. Its finite code constructs menuWords from literal run output; generic run is an explicit interface to the paid ordinary simulator, not an assumption of truth.

**Paid resource bound:** let B=n+2, T=B^a. The maximum padded input m satisfies m≤(T+1)n and hence m+2≤B^{a+2}. Its paid source run time ≤(m+2)^d≤B^{a(a+2)}. Number of menu runs is

    (T+1)(2^a+1)a ≤ B^{3a+2}.

All three inequalities checked in MenuCost2540.lean. A fixed ordinary universal single-tape simulation implementation incurs fixed polynomial overhead in source code length O(a+1), m, paid clock and output length. Actual input padding, parsing and original witness verification also have fixed polynomial cost in those lengths. Enumerating the menu and copying its results uses bounded counters and no unbounded search. Factors polynomial in a absorbed since a≤2^a≤B^a. Thus total time ≤B^{C(a+2)^2} for suitable fixed C (or loosen degree to C(a+2)^C). This exponent is one internal constant for the whole input domain. The actual U_a can be constructed by PR specialization of one fixed universal/interpreter program with binary a, and the degree bound is PR in a. PA proves the context/counter/runtime bound with ordinary finite machine arithmetization; all PR graph totality facts apply to internal a. We have not emitted and checked the full new native machine code here, although earlier actual paid interpreter CL routines exist.

This construction does not need candidate code pinned across inputs; choosing different e,d,t for every F is harmless. It is also stronger operationally than a decision portfolio requiring an entire tree of residual SAT queries answered correctly by one candidate. Here only a single verified witness extraction per covered satisfiable formula is needed.

## 3. Exact new indicators for bare PA and true Π1

Use G2500 finite-grade formalism: G(x)=(x+2)^2 or original exponential g; nested finite prenex arithmetic A_k closed under tails, ordinary Δ0 matrices; literal finite suffix-homogeneity of separately bounded quantifier evaluations at all parameter tuples below each anchor. For standard k≥1 define W^menu_k(a,b0,...,bk) by:

1. a≥k, b0≥a;
2. growth b_{i+1}≥G(b_i) (or g);
3. exact previous finite homogeneity;
4. M_a(F) for every numerical raw F≤b_k (including only positive SAT retrieval; ordinary checker convention as §1).

Let E^menu_k be the existential arithmetic assertion of these finite data. PR except leading existence, hence Σ1 (standard PR graph representation sufficient). All bounded loops and padded-search clocks are PR in the internal parameters. W^menu_{k'} restricts to W^menu_k for k'≥k, using nested A_k and larger prefix. No finite-stage solver with descriptor e≤a has to work on every formula.

**Theorem (ordinary D):**

    Con(PA+D) ↔ ∀ standard k Con(IΣ1+E^menu_k)
    Con(PA+trueΠ1+D) ↔ ∀ standard k ℕ⊨E^menu_k.

Proof forward bare PA: given PA+D model, actual ordinary SAT-to-search self-reduction constructs one paid witness finder (successive variable fixing, polynomial residual growth and independent witness check; PA proves its semantic correctness for each satisfiable input). Choose a large enough internal a≥k containing its code bit-length and degree (e≤2^a). Set t=0 for every F. Full PA finite collection for actual fixed formula tails gives grades meeting finite homogeneity and growth as G2500. Thus each E^menu_k realized. TrueΠ1 forward: if any E^menu_k false standard, its true Π1 negation contradicts that model.

Proof reverse bare PA: compactness of IΣ1 expanded by constants a,b_i and every W^menu_k gives one weak ambient M and same a, all grades (finite prefix property ensures consistency). Cut I=⋃_{standard i}[0,b_i] initial, closed +,×,successor by growth; ordinary Δ0 absolute. G2484/2500 graded truth via literal suffix homogeneity and ambient bounded least failure establishes every full PA induction schema in I. No true Π1 preservation assumed.

For F∈I, let n=rawLength(F) (ordinary PR). Choose grade with F≤b_k. SAT truth is absolute between I,M for such F: actual canonical assignment code has PR bound as a function of F, computed in I and equal in M by total Σ1 graph witness/upward absoluteness; all codes below bound are in initial I and primitive-recursive checker agrees there. If SAT in I then SAT in M. W^menu_k in M supplies t≤(n+2)^a, e≤2^a, d≤a. The bounds are primitive-recursive results in I (now I⊨PA), so these particular choices are all in I even if nonstandard. Pad, paid run and verifier are PR graph computations on I parameters, agree in I and M by totality, upward Δ0 graph witnesses and ambient IΣ1 functionality. Thus M_a(F) holds internally in I for each F. This is where actual bound on advice and padding is essential; arbitrary ambient witness existence would not transfer.

PA now constructs the single specialization U_a of §2 with its one internal degree, both code and degree in I by PR closure. Soundness and menu completeness give ordinary D. This is a PA model of the conventional statement, not an altered guarded language. For trueΠ1 reverse: all E^menu_k standard true implies each finite subset of expanded W realized in ℕ, so use ambient true arithmetic and same initial cut, preserving all true Π1. No implication from mere i.o. local standard witnesses lacking entire finite-grade coverage.

External P≠NP gives standard model of ¬D. Hence either corresponding condition implies the requested conditional independence. The all-k conditions are exact equivalents, not hypothesized as an already existing model of PA+D, though no independent proof of the conditions has yet been obtained. The metatheory is external, while finite menu/padding and resource arithmetic checked separately.

## 4. How this changes the substantive research target

At each fixed finite stage, our original ordinary D criterion demanded one candidate e,d≤a correct on every F≤b_k, an enormous common-prefix task. The menu criterion replaces it by:

- positive SAT formulas alone;
- per-input short program/advice, no uniform success sequence;
- bounded representation search (actual padding), independently verified witness output;
- no negative receipts, true UNSAT certificate or correct decision answers from each program;
- one global cap a retained across the eventual PA grade cut.

This is suited to source-specific ATA witness retrieval: if a geometric structural method supplies a short description of a witness-finding routine for each individual positive source, with actual paid degree and bounded representation overhead, this would satisfy the local coverage requirement directly. One need not compile those local methods into a single global SAT decider **at the finite step**; the portfolio does that later. A more general representation menu can allow multiple verified-safe witness transformations, provided enumeration costs and original witness verification have an actual uniform polynomial-clock bound in a. This is not a claim ATA already supplies such local data.

An exact resource-sensitive profile can be written

    K_a(F) := minimal bit length of a legal program producing a verified
              witness for some Pad(F,t), t≤(|F|+2)^a, degree≤a.

Then M_a(F) is (up to the fixed one-bit convention) “if F satisfiable, K_a(F)≤a+1”. A global **standard** cap a for all F would imply actual P=NP via U_a, hence cannot be established under P≠NP. We need finite graded indicators with increasing internal nonstandard a, not a universal standard witness-compression theorem. Merely knowing a witness has small unbounded description conditional on F is insufficient, since exhaustive search is always a small program; its paid time matters. Nor does polynomial-time verification of certificates imply short/fast production. Existing BRCP covers represented source recipes and small menus, not every F through PA arithmetic grades, so it does not yield this new condition without a further coverage theorem.

The new condition is operationally weaker for a fixed budget, but the portfolio synthesized from it can have code/degree much larger than that budget. Thus individual E^menu_k need not imply the same indexed old E_k with unchanged a. The all-k equivalence follows by PA model construction rather than this false fixed-budget inference. G2516's genuine alternating H threshold still constrains the grade list, and G2524's trueΠ1 robust-window obstruction still applies to the final target. No previous arithmetic barrier is bypassed merely by replacing implementations.

## 5. Verification and novelty scope

- Actual historical PaperII.lean replay; PaddedMenu2540.lean: 11 declarations/11 prints, simultaneous raw semantic and length invariance, exact menu and soundness.
- MenuCost2540.lean: six declarations/four prints, actual padded length, clock and bit-cap menu arithmetic. Total 17 declarations, 15 prints, no sorryAx/custom axioms.
- Actual raw syntax/padding and finite menu controls are semantic checks, not empirical evidence of huge prefix coverage.
- Classical verified-witness portfolios in Ben-David–Halevi [CS0714](https://janos.cs.technion.ac.il/COURSES/238900-13/Papers/Ben-David-Halevi.pdf) Lemma 8 predate our work; earlier G2484/A2486/G2524 used a common correct decider per covered window. The material refinement is the exact local witness-program and padded-information indicator equivalence to bare PA via weak-model compactness and actual PR bounds. No publication novelty claim without further comparison.
- No full ordinary-to-historical PA semantic compiler, no proof of local indicator consistencies or conventional independence, no commit/push.
