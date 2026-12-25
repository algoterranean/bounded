# L946 — Exact section-limit compression, uniformization obstruction, and bounded existential projection

Dependencies: [L902](cycle902.md), [L909](cycle909.md), [L925](cycle925.md), L843/L850. Target remains ordinary conventional TotalDec model under P≠NP alone. We give a concrete strengthening of L925: cone compression can be realized as a limit of actual old FP sections, not arbitrary compactness constraints. On this construction, self-cofinality is exactly a uniformization problem for **ordinary genuine section solvers/reductions**. Absence of a canonical TotalDec model forces one fixed new generator defeating every fixed witness and reduction routine on an entire infinite subsequence, with a sharp three-way explanation of sectionwise coverage failure. We also prove a genuine existential-projection descent for bounded-size additional parameters, distinguishing this regime from unrestricted L925 packing. No P≠NP-only conventional negative nonproof or assumed self-cofinality.

## 1. Actual iterated-ultrafilter realization of L925

Let x be a fixed finite tuple of actual parameters with nonprincipal ultrafilter U, |x|→∞, and M_U its canonical FP hull. Use the actual fixed marked CNF verifier V and the genuine list disjunction D(z) of L925: a verifying word yields its first true selector and a genuine verifying assignment of that entry; any valid entry witness injects into D(z). Enumerate every old internally negative raw formula F_i=[f_i(x)], i≥1 (an external countable enumeration, not assumed computable). Put z_N(x) equal to the actual finite list of its first N entries, for ordinary N≥1. Each z_N is an actual fixed FP function of x, although their degrees need not have a common exponent. For every N, D(z_N) is internally negative in the old hull by finite selector partition.

Take an arbitrary nonprincipal ultrafilter W on the ordinary positive integers N. Define an ultrafilter U* on actual pairs (x,z) by

    E∈U* iff {N : {x : (x,z_N(x))∈E}∈U} ∈W.

This is the pushforward of the displayed iterated ordinary ultrafilter (evaluate U on each section, then W); no fake terms or nonstandard execution rules. Its full projection to x is exactly U. Every old FP equality, P diagram and ambient satisfiability status is preserved. Every fixed slot i is genuine on all sections N≥i. For each old negative B and each fixed new FP witness routine h(x,z), h(x,z_N(x)) is a fixed old FP routine for each N. Consequently the event ¬V(B,h) is U-large in EVERY section, hence U*-large. The identical argument shows D(z) internally negative, since D(z_N) is old negative for every N. Actual old witness transformations persist by ignoring z.

For each old nonreduction F↛A, suppose fixed new actual Q,T,c satisfy global standard witness preservation to a(x) and Q accepts at the represented F. On every fixed section N, substitute the actual fixed FP packing z_N(x) into Q,T,c; this yields an old admissible reduction candidate and certificate. Its acceptance must fail U-largely for EVERY N by the old nonreduction. Hence it cannot accept U*-largely. Thus the entire old degree order/nonorder and full U projection are preserved as in L925, by this more concrete construction. Every old F_i reduces to G=[D(z)] by actual slot i equality and witness injection. For every old ambient-positive F_i, G is ambient positive by actual disjunction. Under P≠NP L902 gives the original ambient-positive hard anchor x; this construction needs no extra assumption to perform compression.

## 2. Exact uniformity sets for newly generated raw formulas

Fix a new generator f(x,z); write F=[f(x,z)] and its OLD interpretation on section N as F_N=[f(x,z_N(x))] in M_U. These section generators are genuine fixed old FP functions, but f_N may change with N. For any fixed ordinary FP witness routine h(x,z), let

    W_h(f)={N : {x: V(f(x,z_N(x)),h(x,z_N(x)))}∈U}.

For any fixed genuine globally admissible candidate (Q,T,c) for reduction to the new anchor D(z), let

    R_(Q,T,c)(f)={N : {x: Q(x,z_N(x),f(x,z_N(x)),c(x,z_N(x)))}∈U},

where Q,T are fixed FP, c is one fixed FP certificate generator, and actual global standard admissibility means

    ∀ actual x,z,F,c,w
       Q(x,z,F,c) ∧ V(F,w) ⇒ V(D(z), T(x,z,F,c,w)).

All tests here refer to actual raw formulas, witness verifiers and actual literal list disjunction. The family of admissible Q,T is chosen externally by actual global truth, as in L902/L909; no effective semantic-checking machine is postulated.

By definition of projection and the genuine canonical hull,

    F internally positive iff ∃ fixed h with W_h(f)∈W;
    F⇝G iff ∃ fixed admissible (Q,T,c) with R_(Q,T,c)(f)∈W.

For EVERY fixed pair of candidates h and (Q,T,c), W_h(f)∩R_(Q,T,c)(f)=∅ as an actual set of N: their simultaneous success at fixed N, followed by actual T, would produce an old fixed FP witness of D(z_N), which is old negative. In particular the two possible coverage modes are disjoint even sectionwise.

More precisely, on an ordinary FIXED section N, the following equalities hold:

    N is in some W_h(f) iff F_N is internally positive in the old hull;
    N is in some R_(Q,T,c)(f) iff F_N ⇝ D(z_N) in the old hull.

The forward implications substitute the actual fixed section. For the first converse take the old witness routine ignoring z. For the second use the old genuine admissible reduction of F_N to D(z_N), extend its relation by the actual equality z=z_N(x) and its old equality guard for F_N, and use the same actual transformation. Global admissibility relative to D(z) then follows on ALL standard x,z satisfying this guard, because the actual D constructor agrees. This lifted candidate may depend on the fixed N (and its finite packing algorithm), and is not asserted uniform as N varies.

Thus one same new anchor is reduction-cofinal iff for every new generator f, W contains some fixed W_h(f) OR some fixed R_(Q,T,c)(f). This is a genuine uniform finite-section criterion for exactly the L902 sufficient model route. Merely knowing all ordinary sections admit some possibly section-dependent solver or reduction is not enough. The required uniformity is one fixed actual FP routine and one fixed globally admissible relation across W-many sections; variable-degree specialized old programs are not executable at zero cost by a fixed FP machine.

## 3. A common Baire obstruction in the section index, under absence of any canonical TotalDec model

Let K be the Stone space of all nonprincipal ultrafilters W on the positive integers N (the Boolean algebra of arbitrary subsets modulo finite). It is compact Hausdorff and Baire; its clopen basic sets are [I] for ordinary infinite I. For each fixed new generator f, let O_f be the union of the clopens [W_h(f)] and [R_(Q,T,c)(f)], over the actual countable families. This open set means exactly that f is covered by the designated anchor (positive or genuine negative reduction) in the associated finite-parameter model. Neither effectiveness of these subsets of N nor metrizability of K is needed.

**Sufficient condition (section uniformization).** If for each fixed f and EVERY infinite I there is some one fixed h or admissible reduction candidate whose success set meets I infinitely, then O_f is dense open. By Baire, a common W belongs to all O_f (there are only countably many actual FP generators). In the resulting actual finite-parameter hull over (x,z), all negative represented formulas genuinely reduce to the negative G. L902 then produces genuine ordinary TotalDec with its compatible actual checker and actual native search; not an abstract partial semantic solver. The hypothesis is about ordinary sections and fixed actual algorithms, not simply pointwise coverage. It is unproved from P≠NP.

**Necessary obstruction.** Conversely, assume no canonical finite-parameter FP model satisfies conventional TotalDec. Then for EVERY W some f is uncovered, since all O_f holding would yield such a model. The countably many closed sets K\O_f cover K. Some has nonempty interior. Choose one fixed f and infinite ordinary set I such that [I]⊆K\O_f. Equivalently, for this one f,

    |I∩W_h(f)| <∞ for every fixed actual FP h,
    |I∩R_(Q,T,c)(f)| <∞ for every fixed admissible Q,T,c.

Indeed any infinite intersection with I would extend to a nonprincipal W on that intersection, contrary to [I]⊆K\O_f. This is a stronger uniform subsequence obstruction than choosing a different new hard formula for each compressed model. For every W containing I the SAME new generator is internally negative and does not reduce to G, while G lies below the complete old negative cone and preserves old degrees and full projection.

Pass to an infinite subsequence of I in one of three exhaustive cases, using §2's exact fixed-section coverage:
1. F_N is old-positive for each N in the subsequence. Then every ordinary section has an actual old witness routine, but every fixed new routine succeeds on at most finitely many indices of the subsequence; this is a genuine witness uniformization failure, not standard unsatisfiability.
2. F_N is old-negative but F_N⇝D(z_N) for each N of the subsequence. Then every section has a genuine old globally admissible reduction, but no one fixed new admissible relation/transformer/certifier covers infinitely many sections; this is an actual reduction uniformization failure even with sectionwise cofinality.
3. F_N is old-negative and F_N↛D(z_N) on every N of the subsequence. Since the list enumerates ALL old negative represented keys, F_N is represented by some old slot, but its first equivalent literal raw-entry slot must have index >N (otherwise the actual bounded slot projection gives a reduction). This is a finite-stage closure failure, not just the raw word's length obstruction.

The statement uses a single generator and ordinary finite section models. It neither derives impossibility of canonical TotalDec from P≠NP nor incorrectly assumes that an infinite descending chain is contradictory.

## 4. Flexible section limits: allow actual finite self-closure attempts, not fixed prefix packing

The preceding obstruction can be made robust against changing the order and additional list contents at each finite test. Use the countable set E of actual fixed old FP list routines z_e(x) such that z_e is a valid nonempty list U-largely and its D(z_e) is old internally negative. Define S_i⊆E by the U-large event that its actual i-th slot equals F_i. Every finite intersection of S_i is nonempty by the previous fixed packing. Let K_E be the closed subspace of ultrafilters on E containing all S_i. It is nonempty compact Hausdorff. If all old negative keys are enumerated and nonempty, K_E has no principal point: for any fixed z_e, choose an old negative raw obtained by sufficiently long genuine tautology padding of one negative anchor, with raw length larger than |z_e(x)| U-largely. Restriction of any verifying word gives an anchor witness; it cannot be a literal slot of z_e, so at least its designated S_i excludes e. The family may be enlarged by harmless extra guard sets if needed, but no global effectiveness is claimed.

For V∈K_E define the actual U* by
    Evt∈U* iff {e: {x:(x,z_e(x))∈Evt}∈U}∈V.
All old negative/order/projection preservation and G negativity hold on every section by the same specialization proof as §1. Every designated slot is correct by V. Define W_h(f),R_(Q,T,c)(f) as in §2 with e instead of N. Thus O_f is again relatively open in K_E, and genuine finite-parameter TotalDec follows if all O_f hold at one V.

The following exact condition does not require predetermined section enumeration or nested literal packings. Call I⊆E compatible with the old cone if I∩S_1∩…∩S_m≠∅ for every finite m. Then [I]∩K_E is nonempty. For every fixed f and every such compatible I, suppose there exists a fixed actual witness or globally admissible reduction routine with success set J such that

    I ∩ J ∩ S_1 ∩ ... ∩ S_m ≠ ∅   for every standard m.

This is precisely relative density of O_f in K_E. Baire yields one common actual self-cofinal compressed model. Conversely, absence of all canonical TotalDec models gives a fixed new f and compatible region I (relative interior of one closed bad set) with the opposite obstruction: for EVERY fixed witness or admissible reduction routine, some finite m defeats it throughout that whole I∩S_1∩…∩S_m. This is independent of how the remaining slots are chosen or what extra old-computable data is placed in the section. It permits actual finite self-closure experiments in the whole compatible region rather than the single rigid prefix scheme. It does not assert every flexible section is locally closed, or any decidable procedure recognizing these semantic success sets.

## 5. Exact existential-projection descent for polynomially bounded new parameters

This more algebraic coding observation applies to an arbitrary extension on actual (x,z) preserving the old P-type (full U not essential), with a FIXED standard bound |z|≤(|x|+2)^b holding U*-largely. Include that P guard whenever needed. Fix a genuine new formula F=[f(x,z)] and an old negative target A=[a(x)]. For each actual P neighborhood S⊆{(x,z): |z|≤(|x|+2)^b} belonging to the new P-type, construct an OLD FP raw CNF H_S(x) by ordinary bounded Cook–Levin encoding of the relation

    ∃ z,w [|z|≤(|x|+2)^b ∧ S(x,z) ∧ V(f(x,z),w)].

Since f,S are fixed actual FP routines and z is bounded as stated, the dense witness length for f(x,z), all intermediate actual computation records and the CNF size are bounded by one fixed polynomial in |x|. Use genuine unary variable names, actual circuit/Tseitin constraints for finite deterministic computation and witness verification, and explicit word length markers for variable z,w. A supplied H_S witness projects actual valid z,w and real computations; conversely from actual satisfying valid z,w, run the fixed algorithms and fill the actual wire/record and witness values to give a genuine H_S witness, in FP. No accepting transcript is guessed without checking.

**Projection equivalence.** F⇝A in the new hull iff for some such S, H_S⇝A in the old hull.

Forward: express the new reduction in the local P-guard form of L909, absorb its fixed represented certifier into the transformer, and restrict its guard to the polynomial size bound. Any actual H_S witness yields actual z,w satisfying the guard and genuine F verifier, hence the actual reduction transformer produces an A witness. This is globally sound for ALL actual x with H_S witnesses, an old actual FP relation/transformer. Reverse: the new genuine witness of F injects into H_S using the actual z and guard, and the old reduction to A survives projection. All witness transformations are actual ordinary FP, no arbitrary new variable-index validity. In particular if old A remains negative, any new F⇝A yields an old internally negative H_S.

**Corollary (new-negative density obstruction).** If old A is reduction-cofinal over the old negatives and F is a new negative with F↛A, EVERY H_S is old-positive. Equivalently for every P neighborhood S of the actual new type, there exist fixed old FP z_S(x), w_S(x) satisfying S and V(f(x,z_S),w_S) U-largely. More generally, if the extension preserves all old negative keys and their reductions to a NEW anchor G, as L925 does, and F↛G, then every H_S is old-positive by the reverse injection and old-negative coverage. This conclusion distinguishes an arbitrary genuinely negative new query reachable from a cluster of old witness-positive sections from one excluded by a single bounded existential projection. For old A cofinal, the criterion is exact: some old-negative H_S iff F⇝A.

This is an actual witnessed polynomial-scale compression of a new formula to an old key under a certified guard, analogous to contracting a bounded ancillary variable with its true local computation constraints. It does not permit taking |z| arbitrarily large relative to x. Unrestricted literal L925 packing generally cannot obey such a fixed bound: the cone includes arbitrarily padded negative raw clones at arbitrarily large fixed polynomial degrees. Thus the guarded existential projection theorem sharply separates a genuine tractable bounded-scale case from the variable-degree self-cofinality problem, rather than asserting that arbitrary concatenated tensors or inputs admit fixed-size projections.

## 6. Scope and next step

The concrete section-limit realization closes the gap between abstract existence of a cone compression and ordinary finite closure tests. Either a local uniformization property on actual old FP sections suffices for genuine conventional TotalDec, or absence of all such models forces one robust f with section-level witness/reduction failure as above. The bounded projection theorem gives a true reduction from genuinely guarded new queries into old SAT keys, not merely degree heuristics. None of these guarantees the uniformization/guarded projection condition under P≠NP alone. In particular do not assume existence of a fixed P selector for unknown SAT witnesses, or uniform simulation of arbitrary specialized degrees in one FP routine. A fruitful next target is an actual native packing policy admitting the flexible section property; the three-way obstruction specifies precisely which feature must be solved. No artificial clocks, fabricated traces, new class separation, Lean mechanization or broad novelty claim.
