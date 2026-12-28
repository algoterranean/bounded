# ATG cycle 1151 — algebraic count-recurrence certification of SAT windows

## Result

C1150 used NP subset P/poly and NP=coNP, together with IO-US, to obtain certified actual SAT search circuits over all polynomial windows of a full nonstandard cut. We now give an alternative route that uses algebraic rather than coNP correctness certificates:

    P != NP,
    constant-free VP^0_Z = VNP^0_Z,
    integer polynomial identity testing for bounded-formal-degree
        constant-free circuits has NP-verifiable zero certificates,
    IO-US.

Under these premises, the same conventional terminal-computation D has a model of full Buss T2 (and true universally closed bounded formulas), using the native compiler interfaces already identified in C1139/C1150. Thus D is independent of T2 if P!=NP. No hypothesis NP=coNP is used, and the correctness certificate is a finite list of concrete arithmetic recurrence identities rather than a certificate of a general coNP Boolean property.

This is not a logical weakening of all C1150 premises: the constant-free algebraic collapse is a stronger kind of circuit assumption than NP subset P/poly, while PIT-in-NP is a more specific certification assumption than NP=coNP. There is no assertion these premises follow from P!=NP or that their joint consistency or novelty is established. The circuit collapse can be narrowed to one explicit Boolean-counting polynomial family.

## 1. Dense polynomial encoding of ordinary CNF verification

Fix length bound N>=1. Encode at most N clauses on at most N Boolean variables by indicator arrays f^+_{cv}, f^-_{cv} (positive or negative literal present). Repeated literals do not change this indicator formula. Pad with tautological clauses; use variable x1 for a tautology even if raw formula is empty (N>=1). Pad unused variables to N. Reject malformed raw syntax separately; the existing marked raw grammar and verifier apply before this feasible encoding. For Boolean assignment x, set

    U_c(f,x) = product_v (1 - f^+_{cv} x_v)
                         (1 - f^-_{cv} (1-x_v)),
    V_N(f,x) = product_c (1-U_c(f,x)).

On Boolean f,x each U_c is 1 iff its clause is unsatisfied, including empty clauses, and V_N is 1 iff the entire formula is satisfied. This is a division-free constant-free integer arithmetic circuit with O(N^2) gates and polynomial formal degree. If padding creates unconstrained variables, the count is multiplied by a power of two, preserving zero/nonzero.

For 0<=i<=N define the formal polynomial

    S_i(f,a_1,...,a_i)
        = sum_{y in {0,1}^{N-i}} V_N(f,a_1,...,a_i,y).

These polynomials obey the literal integer identities

    S_N(f,a) = V_N(f,a),
    S_i(f,a) = S_(i+1)(f,a,0) + S_(i+1)(f,a,1)          (0<=i<N).     (1)

At Boolean input f, S_0(f) is the integer number of satisfying assignments, between 0 and 2^N.

## 2. One constant-free VNP polynomial covers every prefix stage

To avoid an unproved uniform bound across the whole sequence of i, define one family with flag variables s=(s_v) and values a=(a_v):

    G_N(f,a,s) = sum_{y in {0,1}^N}
        V_N(f, s*a + (1-s)*y) * product_v(1-s_v*y_v).

All products inside s*a and (1-s)*y are coordinatewise. The summand is an explicit constant-free VP^0 polynomial, with polynomially bounded number of variables, formal degree, and arithmetic circuit size. Consequently G is in VNP^0_Z by definition.

Specialize s_v=1 for v<=i and s_v=0 for v>i, and unused a-values to 0. A fixed former coordinate now contributes factor 1-y_v, annihilating exactly its y_v=1 summands while substituting a_v into V_N. Each free later coordinate remains y_v. The surviving sum is exactly S_i as a formal integer polynomial in f and a, even when the a-values are not Boolean. This avoids the mistake of equating a merely Boolean functional identity with a formal polynomial identity.

If VP^0_Z=VNP^0_Z (constant-free division-free size AND formal degree polynomial), the family G has circuits with polynomial size and formal degree. Specializing each flag vector gives all N+1 S_i circuits with ONE common polynomial size/degree bound. Their individual descriptions need not be constructible uniformly from N. Only this one explicit G-family needs polynomial algebraic circuits; a global algebraic collapse is a convenient sufficient assumption. Do not substitute a different unrestricted algebraic class or assume that small permanent circuits automatically collapse these constant-free classes.

## 3. Certified arithmetic recurrence instead of arbitrary coNP circuit correctness

A candidate consists of N+1 arithmetic circuits B_0,...,B_N with the indicated inputs, a fixed polynomial size/formal-degree cap, and NP-verifiable PIT zero certificates for all N+1 differences in (1), replacing S by B. The verifier checks the actual circuit syntax, gate-count and formal-degree cap, and constructs the differences explicitly by substitutions and arithmetic gates. The PIT certificates must assert formal polynomial zero in Z, not just zero on Boolean assignments.

The verification relation is ordinary NP in unary N. If all its certificates accept then, by actual soundness of the assumed PIT verifier, the identities (1) hold over Z. Descending external induction on standard N proves B_i=S_i, hence B_0 is exact #SAT for the dense input. Completeness of PIT certificates and the G-circuit assumption give a valid candidate at each N.

There is no need to evaluate enormous integer intermediates. Evaluate the certified B_0 in the ring Z/(2^(N+1)) by modular addition, subtraction, multiplication on O(N)-bit words. Exact integer polynomial identities imply the residue is the true count modulo 2^(N+1), and since 0<=count<=2^N it is zero iff the formula is unsatisfiable. The modulus is a power of two, so no prime search, no field extensions, and no possibility of nonzero count cancellation. If instead using finite-field PIT, a variant chooses a certified prime p>2^N and reduces integer circuits and identities modulo p; it is unnecessary for the main version.

Merely comparing outputs on Boolean inputs is not a formal PIT certificate: x^2-x is the elementary regression. Merely computing #SAT modulo a small fixed prime cannot decide SAT: four satisfying assignments disappear modulo two. Both errors are avoided here.

A stronger deterministic PIT assumption is sufficient but not needed. It is enough that the particular polynomial-size integer circuit recurrence differences have sound, polynomial-length NP zero certificates, with a fixed feasible verifier, for valid families. This is a genuine algebraic specialization of the correctness condition; no claim that ordinary NP subset P/poly alone yields these circuits or certificates. The constant-free algebraic collapse already yields nonuniform polynomial-bit-time exact counting (evaluate modulo the above ring), so this is stronger circuit availability than C1150, not a monotone improvement in every assumption.

## 4. Apply IO-US and take the actual full cut

For each fixed j, N=m^j. Construct a genuine witness-preserving Cook--Levin raw CNF expressing existence of a candidate above, with explicit circuit and PIT proof length caps polynomial in N. On unary input 1^m this relation is in NP with polynomial-size instances, and it has an actual witness for every m.

Use IO-US masking outside an infinite P-decidable S_(j-1); choose a fixed unary FP routine h_j producing verified witnesses on infinitely many indices. Let S_j be precisely those accepted indices in S_(j-1). The S_j are infinite P sets, and a nonprincipal ultrafilter can contain all. This is the same nested extraction construction established in C1150; only the candidate checker changes.

Compile E_m as the physical finite literal fair list of all fixed (j,clocked routine) pairs committed by m enumeration steps. For a marked formula F, reject malformed input, convert to the dense indicator encoding with N=m^j where a candidate covers its length, verify the circuit/identity certificates, then evaluate B_0 modulo 2^(N+1). Return YES iff nonzero; otherwise NO. Every accepted candidate is actually correct on *all* ordinary raw F in its coverage window; no existential internal oracle is used. Dummy default after list exhaustion is never reached on the corresponding U-large coverage event.

On S_j and sufficiently large m, the fixed h_j entry and its fixed preceding list prefix take a common polynomial time in m on all inputs of length<=m^j. Correctness applies to arbitrary actual F at those lengths, not only FP-generated ones. The full initial length cut of the ultrapower comprising all words of length<=m^k for external standard k thus contains genuine first-terminal records for every represented F. The actual nonstandard degree d=m covers all those fixed polynomial horizons because m^c<=2^m<=(|F|+2)^m eventually. The actual capped-degree certificate contains polynomial-size recurrence data in the represented elapsed tally and degree. All relevant code, static rank data, clock and terminal records lie in the cut. Ordinary SAT is bounded and absolute. This gives the exact D in the full cut, which satisfies every standard-true universal closure of bounded PV formulas (in particular all Buss T2 axioms). Under P!=NP, soundness excludes D proofs in T2; the model excludes not-D proofs.

As in C1150 this is the mathematical full-cut/native enumeration argument, with literal code/clock and raw-CNF grammar translation interfaces from the previous native compilation work. A full textbook source-calculus Lean formalization of this new result is not claimed.

## 5. Why weaker standard teaching-set verification is insufficient

A fixed polynomial-sized positive-example list does not by itself certify arbitrary candidate search circuits of a larger polynomial size cap. If a correct circuit C fits strictly below the cap by enough gates, alter it to output a non-witness on a single satisfiable but untested formula F0, using a hardwired equality comparison with F0 and a conditional output mux. Overhead is O(length(F0)+output length), so the modified circuit can stay under cap while passing every example. Choose F0 with at least one non-satisfying assignment (e.g. a unit-constrained padded formula); there are exponentially many positive formula encodings. Hence one cannot just replace global correctness certificates with polynomial teaching samples for unrestricted polynomial-size circuits with size slack. The arithmetic recurrence is a global identity condition, and is not vulnerable to this specific patch construction.

## 6. Verification and literature

Lean 4.26.0 checked nine supporting lemmas: exact completion counts, positivity/witness equivalence, modular recurrence, modulus 2^(N+1) sufficiency, selector and literal factors. Python checked 256 Boolean dense CNFs, 11,776 masked prefix/count cases including non-Boolean symbolic evaluations, and five fully expanded multivariate symbolic recurrence identities over Z; also tested Boolean-functional-vs-formal identity and small modulus failure. This is not kernel verification of VNP collapse, PIT certificates, IO-US, or native source calculus.

Primary sources:
- Grochow--Pitassi, Circuit complexity, proof complexity and polynomial identity testing https://arxiv.org/abs/1404.3820 (algebraic proof complexity and PIT axioms; this proof uses a counting recurrence, not IPS equivalence).
- Kabanets--Impagliazzo, Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf (formal PIT; derandomization context).
- Burgisser et al., constant-free Valiant classes discussion https://arxiv.org/pdf/0710.0360 (formal degree; no assumption about completeness of permanent in this setting).
- Paper II exact IO-US and literal enumerator at https://github.com/algoterranean/bounded/blob/a43302e52ce6fe3a8eaac525bddbfa85df1fcf55/papers/PAPER_II_Conditional_SAT_Independence_Rev1079_Expanded_Diagrams.tex .
- C1150 certified circuit windows and C1149 horizon transfer.

Next: investigate whether *ordinary SAT search circuits* rather than exact counting circuits can acquire similarly checkable recurrence certificates with no stronger count-complexity premise, or whether an explicit low-degree proof-system/ATG representation blocks that reduction. Seek a substantive new route if PIT-certified arithmetic identities cannot weaken the assumptions. No pause.
