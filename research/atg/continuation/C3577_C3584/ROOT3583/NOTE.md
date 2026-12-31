# ROOT3583 — canonical receipt computational complexity and witness information separate

## Main theorem (standard semantics of actual canonical G3574)

G3574 proved the exact YES fiber: given one genuine canonical YES for a fixed E,D,F, the canonical pair (Z',a') is accepted iff Z'=the forced physical trace Z and a' is an actual marked Val witness of F. NO has exactly one canonical pair, with assignment zero; unmarked dummy likewise. We now compare two independent quantities:
- deterministic physical trace cost, including bit access to the unique Z;
- information in a uniform canonical reply, H=log₂ of the number of possible pairs (uniform Shannon entropy and min-entropy coincide). On YES, H=log₂ #Val(F); on NO, H=0. This is not algorithmic information complexity of a particular assignment and does not assert that entropy alone measures search difficulty.

**Orthogonality theorem.** There exist two families of actual ordinary SAT instances, each with one fixed globally correct standard native decision code (separate codes allowed) on which YES is guaranteed:
1. H=0, fixed known valid assignment, exact timely elapsed and sign known, but indexed access to the unique forced true physical trace is EXP-complete (ROOT3575). The code still may take exponential time off its positive easy family; this does not imply P=NP.
2. Whole actual canonical trace is uniformly FP producible (indeed a syntactically recognizable positive family), yet counting the canonical reply fiber is #P-complete under polynomial-time metric reductions, approximating H to additive error strictly <1/2 deterministically is NP-hard, and sampling an approximately uniform canonical reply within total variation <1/4 in randomized polynomial time implies NP=RP. These statements use the actual raw grammar/Val and fixed exact frame, not arbitrary proof objects.

Thus even perfect knowledge of the computation sign, time and entire physical history does not identify the genuine witness freedom. Conversely witness-choice entropy zero does not make the physical trace efficiently representable. This is a specific theorem about the historical conventional-D proof interface, and provides a rigorous answer to the user's earlier witness-information-profile idea. It does not yield a new general independence theorem or establish that a refuter must sample uniformly; no broad novelty claim for ordinary #SAT or elementary sampling hardness.

## Proof of 2: an actual known-positive, one-extra-witness transformation

Given arbitrary ordinary legal CNF F with variables x_0,…,x_(k−1), k≥1 (unused variables explicitly named or pinned before translation as necessary), introduce fresh selector z=x_k, and actual CNF

    H_F := (z ∨ ¬z)
        ∧ ∧_{C∈F}(¬z ∨ C)
        ∧ ∧_{i<k}(z ∨ ¬x_i).

This is the exact old raw CNF with each clause emitted by historical N.encode_formula, unary variable names. The tautology ensures z is in scope and final unit-like clauses ensure exactly width k+1, even if F has empty clauses. Both branches:
- z=0 forces all x_i=0, and every guarded original clause is true, giving exactly one satisfying assignment.
- z=1 satisfies every new side clause, original clauses require precisely F, yielding a bijection with satisfying x.
Consequently #Val(H_F)=1+#SAT(F). The extra branch is genuine marked assignment all zeros of width k+1; no alternate padding/width allowed by actual verifier. This reduction is polynomial in explicit raw formula and variable count (unary names at most O(k)); if empty source or variable-free, trivial special case or explicit uniquely pinned extra variable.

The image has a syntactic polynomial-time recognition: fixed first marker tautology on the last variable, fixed suffix of all z∨¬x_i in canonical index order, all intervening clauses contain the leading fixed ¬z guard. This recognition verifies the known zero assignment independently. A fixed native deterministic program e* parses this pattern and returns YES on it, otherwise runs ordinary exhaustive correct SAT. For image instances it is polynomial time, uniformly polynomial trace size in input; actual emitted trace and clipped clock computed by physical simulation with fixed degree bound. Standard native compile external (finite ordinary deterministic parser, exact polynomial length/replay), finite actual packed checks below use a fixed constant YES code directly on the guaranteed-true restricted domain (not claim constant YES is globally sound). Choose d fixed large enough for actual recognizer+output. On the image, G3574 gives exactly one Z and the 1+#SAT(F) different assignments.

Count reduction is exact: given count of canonical pairs subtract 1; standard #SAT #P-complete. Membership of restricted count in #P follows from guessing exactly k+1 assignment bits and checking actual Val in polytime, since trace is forced. The result is metric #P-complete for the known-positive family, with correct sign and supplied/efficiently generated real trace. Approximation of log₂ cardinality within <1/2 distinguishes #SAT(F)=0 (H=0) from #SAT(F)≥1 (H≥1). deterministic approximation would decide SAT in P. For uniform sampling, the mass of valid z=1 witnesses is s/(s+1)≥1/2 on SAT F, zero on UNSAT F. A sampler within TV<1/4 returns a valid z=1 assignment with probability >1/4 on SAT. Independently check Val(H_F,a) and z=1 (the sampler may emit invalid codes); never accept on UNSAT, repeat at least 3 fixed times (success >1−(3/4)^3>1/2). This is an RP SAT algorithm. Even supplying actual full physical trace does not change the conclusion because it can be computed efficiently on this family.

The ordinary #P and sampling statements are standard counting-complexity consequences; novelty is their *exact* separation within G3574's literal canonical receipt semantics and ROOT3575's simultaneously high deterministic trace cost at H=0. Underlying #SAT hardness classical (Valiant 1979, The Complexity of Enumeration and Reliability Problems). Do not conflate this with a proof-complexity lower bound for arbitrary KPT sources.

## Verification
Finite Lean combinatorial list identity and actual CNF gate semantic equivalence plus native old raw Val and actual packed signed Q controls. Standard-structure fiber use of checked G3574 theorem. Uniform distribution counting/sampling hardness external.
