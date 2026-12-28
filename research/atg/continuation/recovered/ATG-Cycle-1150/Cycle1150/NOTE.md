# ATG cycle 1150 — constructive certified circuit windows and exact LCC slowdown obstruction

## Executive result

A different certificate-based enumeration supplies uniform time horizons in an actual full cut, under the combination

    P != NP,     NP subset P/poly,     NP = coNP,     IO-US.

Specifically the last three assumptions imply consistency of conventional D (the exact native terminal-computation P=NP sentence) with full Buss T2 and the true bounded-universal theory in the textbook interpretation, subject to the existing native/source compiler interface. With P!=NP, standard soundness makes D independent throughout that range. The NP=coNP assumption supplies feasible certificates of circuit correctness; IO-US supplies a uniformly generated sequence of certified *circuits*, rather than just a certificate for each separately represented formula. This is not claimed from P!=NP alone or any one of the additional assumptions.

We also establish that the literal sequential fixed-prefix LCC interpreter in Paper II cannot have the LH property of Cycle 1149, because slow generators in its fair list cause unbounded external polynomial degrees even on short standard inputs. Thus an altered interpreter and resource certificate really are necessary.

## 1. Review of the exact IO-US/LCC route

Pinned source, Paper II, revision a43302e52ce6fe3a8eaac525bddbfa85df1fcf55:
https://github.com/algoterranean/bounded/blob/a43302e52ce6fe3a8eaac525bddbfa85df1fcf55/papers/PAPER_II_Conditional_SAT_Independence_Rev1079_Expanded_Diagrams.tex

IO-US: for every ordinary polynomial-time unary generator g(1^m) of raw CNFs with infinitely many genuinely satisfiable outputs, a fixed ordinary polynomial-time unary routine prints verifying assignments for infinitely many m. On every infinite P-decidable subset S the same assertion applies by masking g outside S with an unsatisfiable formula.

The LCC decider E_m in Paper II contains the finite literal list of clocked generator/routine pairs emitted by the first m stages of a fair enumeration. On input F it serially executes each listed generator g_i(1^m), compares its exact raw result to F, and on a match tests a candidate positive or negative certificate. For any single represented F, some fixed standard list prefix provides a correct certificate; hence a fixed polynomial in m bounds its actual first-terminal elapsed time. The polynomial exponent can depend on the input representative. D uses the same degree d=m for all. This does not give C1149's LH (one common actual represented elapsed horizon for every input in a given represented length window).

## 2. Exact slowdown obstruction for the sequential interpreter

Assume the canonical unary hull M has polynomial length scale m, and the original literal sequential LCC interpreter just described satisfies D in M. Let t be any represented unary elapsed horizon; t <= m^C for some fixed external C.

Choose a standard clocked FP generator g that performs at least m^(C+1) genuine elementary steps before returning a fixed raw word (simple counted dummy loops). The fair literal enumeration of ordinary routines contains such a generator at some fixed standard list position i. The finite list prefix before i contains only finitely many generator outputs, as represented elements of M. Each can equal at most one standard raw word. Choose a nonempty valid standard CNF F distinct from every one of those outputs, and from any other fixed shortcut cases. This exists because there are infinitely many distinct standard encodings. All the finitely many comparisons fail on one U-large event. Also the fixed prefix is committed for U-large m. The actual sequential interpreter must therefore execute the slow generator before it can halt by a later match. Its time exceeds t on that event.

The selected F is standard and hence length<=m for nonstandard m. Therefore no represented common horizon bounds this interpreter on all F of length<=m. The argument uses the exact nonoptimizing sequential simulation of ordinary generator codes, not a lower bound for all possible algorithms. If a variant's enumeration omits deliberately slow descriptions or uses resource-fair parallel simulation, this particular obstruction need not apply. A deliberate delay based on the first matched generator index can likewise produce a genuine D-witness with no LH even if a different faster witness exists. Thus D alone, including an explicit LCC witness, does not entail LH for that witnessing code.

## 3. Conditional construction: correct circuit certificates

Suppose NP subset P/poly. Standard polynomial-size decision circuits for fixed padded SAT lengths can be turned into polynomial-size *search* circuits, by feasible padding/restriction and sequential self-reduction with circuit copies. For every N there is a circuit of size <=(N+2)^a, for a fixed sufficiently large standard a, that on each represented padded raw F of length<=N returns a satisfying assignment whenever one exists. Use a fixed encoding of length (including a marker) and assignments of length bounded by |F|+1; malformed formulas always reject.

For such a candidate C, define actual correctness:

    Correct(N,C) iff forall legal F of size <=N, forall padded w,
        V(F,w) -> V(F,C(F)).

Input to this predicate includes 1^N and the explicit circuit code. Its complement has polynomially bounded existential counterexamples (F,w), with a feasible check, so Correct is a coNP language. Under NP=coNP there exists a single ordinary feasible verifier Cert(1^N,C,z) with polynomial bound on z, sound and complete for actual Correct. We require this *standard* soundness/completeness, not a proof of it inside PV1. The later model is a full initial cut of an elementary extension of standard arithmetic, so no stronger unverified proof-system soundness premise is needed.

For each fixed standard j>=1, on input 1^m form a genuine SAT CNF g_j(1^m) encoding existence of a search circuit C for N=m^j, with size <=(N+2)^a, together with valid z. This is an ordinary NP predicate in unary m, with polynomial witness and verifier (its polynomial degree may depend on j). Use the witness-preserving feasible Cook--Levin compiler; all allowed constants, padded circuit encodings, and horizon parameters are physical strings. Extract C,z from a verifying solution. The generator outputs satisfiable formulas at every m by the circuit upper bound and certificate completeness.

## 4. Nested P-neighborhoods from IO-US

Begin S_0 = positive integers. Inductively, given infinite P set S_(j-1), mask g_j outside S_(j-1) by a fixed contradictory CNF. It has infinitely many satisfiable outputs. IO-US yields a fixed FP routine that finds verifying assignments infinitely often. Decode its C,z; define S_j subset S_(j-1) as the set of m on which the routine returns a genuinely valid correctly sized circuit and Cert accepts. S_j is infinite and P-decidable (all routines fixed, j fixed and m unary). Record that fixed circuit-producing routine h_j. The sequence choices need not be uniformly computable; no effective construction of the ultrafilter is asserted. A nonprincipal Ufilter containing all S_j exists by finite intersection.

For each fixed j, Ufilter-largely h_j gives an actual correct search circuit covering *every* valid F of length <=m^j, not just the F outputs of some fixed unary program. This is the missing uniformity.

## 5. One genuine native code, joint windows, and full T2

Use a different finite literal list interpreter E_m. Enumerate all fixed pairs (j, ordinary explicitly clocked FP routine h) fairly, retaining the complete entries produced by the first m actual elementary steps. The code constructor hardwires unary m and the list in polynomial time in m, as in Paper II's actual literal loader and native interpreter method. On marked F:

1. Reject malformed F directly using its raw validator.
2. For each entry compute its data, including N=m^j, C,z=h(1^m). Test the explicit size condition, Cert(1^N,C,z), and coverage |F|<=N.
3. At the first accepted candidate, evaluate C(F). Output YES if V(F,C(F)) succeeds and otherwise NO.
4. Use dummy default after finite list exhaustion (never reached on the relevant coverage events).

Every accepted circuit is actually correct for the entire covered window. There is no need to check consistency between programs or to blacklist indices using internal witnesses. On S_j, h_j occurs in one fixed finite prefix for sufficiently large m and produces a valid covering circuit. For *every* F of length <=m^j, the original sequential interpreter therefore halts correctly within one fixed polynomial m^{c(j)}, independently of which F is evaluated. All earlier entries have fixed j' and fixed clock degrees; their computation and certificate checking and reading F cost polynomial in m with a common bound over that finite prefix. E_m itself has polynomial-size native code. There is no assumed uniform polynomial degree across all j.

Take a nonprincipal ultrapower of the standard PV structure along Ufilter. Let I be its full initial length cut of all words of length <=m^k for some external standard k (and the corresponding numeric length sort). This is closed under all PV functions; bounded formulas are absolute. Hence it satisfies full Buss T2 (PV-language presentation) and every true universally closed bounded axiom. For any marked F in I, choose fixed j with |F|<=m^j. The correct first terminal record on the coverage event has length polynomial in m and hence lies in I. This applies to arbitrary F in I, not only FP-generated words. OrdinarySAT truth is absolute since the verifying assignment length is bounded by a polynomial in |F|. Let d=m. For each such j the genuine elapsed bound m^{c(j)} is eventually <=2^m<=(|F|_raw+2)^m. Static code certificate and the actual capped-clock certificate are polynomial in the represented code, tally, and degree and lie in I. Therefore E=[E_m],d=[m] witness the literal D in I, with LH.

This is a paper-level native extension construction using the existing literal code loader, padded circuit evaluator, and capped clock from Paper II/C1130/C1139. It requires exactly those textbook/source verifier and record compilation interfaces; this cycle's Lean only verifies the abstract certificate/window logic, not the full native compiler. It is not a claim of an end-to-end new Lean independence theorem.

**Conditional consequence.** If ordinary P!=NP, NP subset P/poly, NP=coNP, and IO-US, then the literal conventional D is independent of full T2 (and all standard-sound subtheories admitting this interpretation), with the construction above giving nonproof of not-D and standard truth giving nonproof of D. It applies in the NP=coNP world, distinct from the earlier robustly-often-P route based on assumptions implying NP!=coNP. It does not say the hypotheses follow from P!=NP, that they are all known to coexist, or that the conditional theorem is novel. The conceptual gain is the *uniform construction of complete circuit windows* using actual certificates and a local unary witness premise.

A weaker sufficient replacement for NP=coNP is just an NP-certifiable sound correctness relation for a rich enough family of polynomial search circuits at every window. We do not derive this from NP subset P/poly. Likewise, IO-US only for the padded circuit-certificate search generators on the chosen P-neighborhoods suffices; global IO-US is a convenient stronger premise. Infinitely-often nonuniform SAT circuits alone do not ensure a nested infinite sequence of P-neighborhoods; this argument uses global polynomial circuit availability.

## 6. Additional exact relation: IO-US models with ambient SAT correctness

If one runs the original IO-US LCC construction with the direct dichotomy (on each infinite P neighborhood choose infinitely many verified positives, or finitely many ambient positives and remove them), the resulting canonical hull M has ambient-correct SAT for every represented raw formula. Via witness-preserving Cook--Levin this is bounded existential elementarity in the actual ambient ultrapower.

If a D-witness E in this M has LH, its universal open window assertions of C1149, restricted to bounded F,w and old parameters, must hold in the ambient ultrapower: a violating tuple of bounded lengths would be a bounded existential counterexample, and would reflect into M. In particular at window n=m, E's time and code are bounded by fixed polynomial powers of m. Unrolling its actual bounded run yields standard polynomial-size SAT circuits on infinitely many input bounds m (and all smaller padded words). Consequently almost-everywhere superpolynomial SAT circuit lower bounds would rule out LH for **every solver in this ambient-existentially-elementary canonical hull**, even though the LCC theorem can give pointwise D. This is separate from the deliberate slow-program barrier of Section 2, which applies to the original algorithm without any further hardness premise.

## 7. Verification and references

- Paper II pinned source above, exact LCC fair enumeration and IO-US masking.
- Cook--Krajicek, Consequences of provability of NP subset P/poly: https://www1.karlin.mff.cuni.cz/~krajicek/steve.pdf (decision-to-search circuit reduction and correctness formulation).
- C1149 cofinal initial completion/window transfer; C1126 constructive circuit description criterion; C1139 native interpreter and bounded record bridge.
- Lean 4.26.0 checked seven abstract statements on first eligible candidate, certificate soundness and uniform window coverage, and finite-prefix exclusion of standard codes. No sorryAx. Python checked 423,369 circuit-window cases, 671,238 input verdicts, and 2,700 slow-prefix controls. These are finite logic controls, not proofs of the complexity assumptions or full native object-calculus integration.

Next: seek to weaken the global NP subset P/poly and correctness-certification assumptions, or turn the uniform circuit selection proof into a formal direct CNF nonrelativizing implication. In particular analyze whether an internally verified *candidate refuter* can replace a complete standard circuit-correctness certificate without reviving the earlier unknown adaptive coverage. Stay focused; no pause.
