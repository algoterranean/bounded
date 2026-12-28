# ATG cycle 1152 — reusing the IO-US negative checker to certify full-window circuits

## Result

We remove the separate NP=coNP (or PIT-in-NP) *standard correctness-checking* premise from the full-window construction, IF an ordinary IO-US unary hull has represented correct circuits for the required windows. We prove an exact local circuit representation criterion and a proof-theoretic sufficient hypothesis for it: IO-US together with provability in the true universal PV theory U of infinitely often padded polynomial-size SAT search circuits. Under standard P!=NP this suffices for literal D independence in full T2, subject to the established textbook/native compiler interfaces. This replaces, rather than is proved logically implied by, all of the previous C1150 assumptions. Global ordinary NP subset P/poly alone is not shown to supply represented circuits.

## 1. The genuinely stronger soundness consequence of IO-US

Paper II defines a single fixed FP negative-checker R(1^m,F,c), with cofinite compatibility against each fixed FP unary witness routine h. Precisely, for every fixed h, for all sufficiently large m there is no actual key F and supplied negative certificate c such that

    R(1^m,F,c) and V(F,h(1^m))

both hold. This quantifies over all actual raw keys and supplied data for that fixed h. See pinned Paper II source, lines 275--311:
https://github.com/algoterranean/bounded/blob/a43302e52ce6fe3a8eaac525bddbfa85df1fcf55/papers/PAPER_II_Conditional_SAT_Independence_Rev1079_Expanded_Diagrams.tex#L275-L311

The checker need not be standard-sound on arbitrary key/certificate pairs. However under IO-US:

**Lemma (eventual ambient soundness along feasible pairs).** Fix ANY two ordinary FP unary routines g,c. Only finitely many m can simultaneously satisfy R(1^m,g(1^m),c(1^m)) and ambient Sat(g(1^m)).

Proof: Construct the ordinary FP unary generator which outputs g(1^m) if its R certificate checks, and a fixed contradictory CNF otherwise. If there are infinitely many false acceptances, this generator has infinitely many actual positive outputs. IO-US supplies one fixed FP witness routine h genuinely succeeding on infinitely many indices. Each such success has the accepted R certificate, contradicting eventual compatibility with this fixed h. Thus bad acceptances are finite. This uses no global semantic validity test for R, no NP=coNP, and no separate proof system completeness premise. It does not make R standard-sound on arbitrary sequences.

For the direct IO-US version of Paper II's nested neighborhoods, choose the positive branch whenever a generator g has infinitely many ambient satisfiable outputs on the current infinite P set S; mask to S to get infinitely many verified witnesses on a P subset. Otherwise remove the finitely many positive indices, choose a tailored valid negative spec on the remaining truly negative P set and use the permit learner. Proceed as the existing proof. Each fixed represented formula is then ambient-positive with a represented witness, or ambient-negative, on some Ufilter-large event. Thus the canonical unary PV hull M is Sigma_1^b-elementary relative to its actual standard ultrapower for bounded NP search (using the verifier-preserving Cook--Levin reduction for arbitrary feasible relations). We use this property for extracting represented correct circuits from *internal* circuit correctness, and use the preceding eventual-soundness lemma for fixed candidate prefix safety.

## 2. Use R to certify any represented candidate circuit

For an explicit padded search circuit C covering all raw CNF formula lengths <=N, let Bad(N,C) be the actual ordinary marked CNF encoding existence of a counterexample

    V(F,w) and not V(F,C(F)), |F|<=N.

The exact padding, circuit evaluation, marked verifier, and witness-preserving Cook--Levin compiler have polynomial bounds in unary N and the circuit code. This is an NP verifier, even though Correct(N,C) is coNP. Ensure malformed circuits are rejected by a separate feasible syntax and capacity check.

For fixed unary FP producers of N,C, the word Bad(N,C) is itself represented. Suppose in the direct IO-US hull M a represented search circuit C is correct on ALL internally represented formulas of lengths <=N, i.e. no represented witness of Bad exists. The ambient elementary property of Section 1 implies the same Bad word is genuinely unsatisfiable on a Ufilter-large set. Negative certificate coverage of LCC supplies some fixed FP unary producer of an R certificate on a Ufilter-large set.

Furthermore, any earlier fixed tuple (candidate producer, cap producer, certificate producer) in a literal enumerating program is eventually ambient-sound on its accepted cases by the lemma: its Bad word and certificate are fixed feasible unary sequences independent of the tested F. Therefore a finite prefix can be made simultaneously ambient-sound by discarding finitely many m. We no longer need a standard-sound circuit correctness certificate verifier; the particular checker whose source and compatibility are already proved suffices along fixed prefixes.

## 3. Exact local circuit representation criterion

Let M be the direct IO-US canonical unary hull, length scale m, with LCC R as above. The following are equivalent at the mathematical native-compiler interface (under the checked verifier/clock translation):

(A) For every external standard j>=1, M contains a represented search circuit C_j correct on all represented formulas of lengths <=m^j (or with a represented larger capacity N_j>=m^j; ordinary padded length guards are fixed). No common polynomial degree in j is demanded. Every individual represented circuit description has length at most a standard polynomial in m.

(B) There is a represented native solver with the literal D property and local uniform elapsed horizons LH on every represented length window, as in C1149.

Moreover when (A) holds we get a model of D in the ENTIRE ambient full polynomial length cut, not merely M.

### (A) -> (B) and the full cut

For each j select fixed FP producers of N_j and C_j and the negative R certificate for Bad(N_j,C_j) as in Section 2. Generate finite literal list E_m by committing every complete entry in the first m actual steps of a fair enumeration of fixed circuit/cap/certificate-producing clocked routines. On marked raw input F, reject malformed syntax, then for each entry:
- compute N,C,c and check syntax/coverage |F|<=N;
- form genuine Bad(N,C) and verify R(1^m,Bad(N,C),c);
- on acceptance of the first suitable entry, evaluate C(F) and check its output; return YES iff it verifies, otherwise NO.

If the list is exhausted use a default output. All computations involving variable routine degree are actual standard sequential interpreter steps, not hidden oracles.

For every standard j there is ONE fixed finite prefix containing the chosen (N_j,C_j,certificate) producers. It is committed for sufficiently large m and its distinguished entry succeeds Ufilter-largely uniformly for all ordinary F length<=m^j. Every preceding tuple is ambient-sound on accepted cases for all sufficiently large m by Section 1, **independently of F**. Intersect these finitely many cofinite events and the coverage event. The same fixed prefix halts correctly with ambient SAT truth for every actual F in the entire window. Its bounded first-prefix work is a polynomial in m, uniformly across that window. No variable-index certificate soundness or false acceptance on an unrepresented candidate is inferred.

E_m's code and the list are polynomial-size in unary m by the actual compiler already used in Paper II. Choose d=m. For each window, the fixed bound m^k on elapsed time and packed record length gives the literal first-terminal and capped-degree witnesses in the polynomial full length cut of the standard ultrapower, since eventually m^k<=2^m<=(|F|+2)^m. That initial cut is closed under all PV operations and bounded formulas are absolute, so it models full Buss T2 and all true universally closed bounded axioms. All F in the cut, including NOT merely FP-generated formulas, are covered because every actual window was correct. For a represented F in M itself, fixed-prefix bounded simulation constructs actual record representatives as FP(m), proving D and LH there as well.

### (B) -> (A)

At each represented window m^j, obtain a represented horizon t; request the larger length bound also covering every padded self-reduction query. Bounded simulation of E through t gives Boolean circuits for the verdict on that window; append feasible decision-to-search self-reduction and output verification. Code and t are represented, polynomial in m, so the resulting circuit is represented by fixed PV compilation for this window. Internal D correctness and bounded prefix induction show search correctness across represented inputs. Equivalently use C1149's U1--U3 open window checks. This proves (A). This proof is not a global fixed standard exponent bound relative to formula length; the degrees of circuit growth relative to m can vary with j.

Thus the issue is precisely represented correct local circuits, NOT a separate standard certificate system. For C1151 algebraic partial-count candidates an analogous argument uses a bounded NP witness of a nonzero recurrence identity to define Bad. If actual correct circuits are represented on all required windows, R checks their Bad formula without a global PIT-in-NP assumption. Algebraic circuit existence in standard arithmetic alone is not shown to imply their representation in this hull.

## 4. A concrete sufficient provability premise and finite-learning interpretation

Let U denote the true universal textbook PV theory (standard polynomial-time functions). For some fixed a, suppose U proves the following infinitely-often padded SAT search upper bound:

    forall b exists n,C
      (n>=b and |C|<=poly_a(n) and Correct(n,C)).

Here n and b are in the length sort, i.e. have actual unary/length representatives; it is the up-to-n padded raw target with correctness universally quantified over bounded formula/assignment encodings. Padding relates this to the usual fixed-polynomial i.o. upper bound, but we state the exact version rather than asserting arbitrary formalization equivalence. The all-lengths U-provable SAT upper bound implies this hypothesis.

Since the IO-US canonical M models U, for b=m^j it contains a represented n>=m^j and a represented correct search circuit C. The circuit and n have a fixed polynomial length bound in m since M is a singly generated PV hull. Thus criterion (A) holds. By Section 3, literal D has a model of full T2. Standard soundness when P!=NP excludes a proof of D. In particular:

    P!=NP + IO-US + U-provability of the i.o. padded polynomial search-circuit upper bound
      ==> conventional D independent of full T2.

This new route does not assume NP=coNP or PIT-in-NP or global actual SAT in P/poly, but uses the stronger metamathematical availability hypothesis of a U proof (or the following equivalent finite-game witness). It is not a proven logical weakening of the entire earlier set of assumptions; consistency of the combination is not established.

The U axiom system is universal. By the standard KPT witnessing theorem the hypothesis is equivalent to existence of a fixed finite number r and FP terms which, given a unary base bound, propose suitable horizon/circuit candidates and win a counterexample game against any r legal challenges. Invalid descriptions are trivially rejected by syntax; each genuine challenge to a valid circuit includes formula and satisfying witness it fails on. Conversely the true universal disjunction of r one-round wins is an axiom of U; classical finite reasoning yields the i.o. upper bound. This is a finite-round *actual* equivalence-query learner for the padded SAT search problem with variable horizon, not merely a statistical approximate learner.

Direct interpretation under IO-US: starting on any infinite P-neighborhood, evaluate the first candidate on unary parameter and ask if its Bad formula is satisfiable infinitely often. If yes use IO-US to produce a fixed FP counterexample on an infinite P subset, evaluate the next candidate, and refine. If not, remove finitely many bad indices and get a sound candidate. A fixed finite r precludes indefinite counterexamples on the last infinite subset. Interleave this procedure with the original IO-US LCC neighborhood construction for all base powers m^j; it yields represented correct local circuits. The internal provability hypothesis is an easier sufficient test, while this direct argument shows why a finite interactive learning result rather than arbitrary existence of circuits is the relevant reduced obligation.

Contrapositive (same interfaces): assuming P!=NP and IO-US, a proof of not-D in T2 would entail unprovability in U of every such fixed-degree i.o. SAT search-circuit upper bound. Compare the existing literature on circuit upper-bound unprovability; we do not claim novelty for KPT learning itself.

## 5. Remaining obstruction

Standard NP subset P/poly alone says correct circuits EXIST in the ambient ultrapower. It does not say they are represented in the singly generated hull. Ambient Sigma_1^b elementarity preserves witness existence, not this Sigma_2^b circuit-existence property. A standard circuit may be too information-rich to be produced by a fixed polynomial-time unary routine; finite tests can be passed by wrong circuits. Likewise VP^0=VNP^0 alone supplies nonuniform count circuits, not their represented existence. The certificate issue for represented candidates is now eliminated by the two-level use of IO-US/LCC, but representation/learning is the remaining proof obligation. One cannot simply invoke NP subset P/poly inside M from its standard truth. A finite learner or a genuinely justified construction of represented circuit producers would advance this route; aim for that or a new nonrelativizing approach rather than a further restatement.

## 6. Verification and references

- Paper II source cited above (exact fixed checker safety, direct IO-US masking, literal fixed-prefix interpreter).
- Cook--Krajicek, Consequences of the provability of NP subset P/poly, https://www1.karlin.mff.cuni.cz/~krajicek/steve.pdf (KPT circuit witness, search-to-decision circuits).
- Carmosino--Kabanets--Kolokolova--Oliveira, learning-uniform interpretation of KPT circuit upper bounds, https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/CKKO21.pdf (same learning viewpoint; no novelty claim).
- C1150, C1151, C1149 and C1139 native compiler/clock checkpoints.

Lean 4.26.0 checked six abstract filter/ambient-reflection/finite-window lemmas without sorryAx. Python checked 1,216 finite reflection/filter cases and 36,000 uniform input-window cases with potentially unsound certificate acceptance off the selected region. These support the finite-prefix logic; they do not formalize the IO-US learner, full cut, native source compiler or any complexity assumptions end-to-end.
