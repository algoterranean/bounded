# ROOT1271 — The two assumptions in one information-theoretic language

## Claim ROOT1271.1 (exact worst-case witness-information characterization)

Fix a deterministic universal machine with polynomial-overhead simulation, and use Levin's conditional measure
Kt(a | x) = min_p { |p| + ceil(log_2(t+2)) : U(p,x) produces a in t steps }.
For a legal satisfiable raw CNF F of length n let W(F) be its nonempty set of verifying marked assignments and
H(F) = min_{a in W(F)} Kt(a | F).

Then P != NP is equivalent to:

For every fixed positive integer c, infinitely many satisfiable F satisfy H(F) > c log_2(n+2).

Proof. If P=NP, SAT self-reduction gives a single fixed deterministic program returning a verifying assignment on every satisfiable F in polynomial time. Its code length is constant and the log-runtime is O(log(n+2)); hence one c bounds H everywhere. Conversely, if for some c only finitely many satisfiable F violate the displayed bound, on F enumerate every program of length <= ceil(c log_2(n+2)), run it for at most 2^{ceil(c log_2(n+2))} steps, and check every candidate against F. Both the number of programs and their per-program runtime are polynomial in n, as is checking polynomial-length assignments. Hard-code the finitely many exceptional formulas and their valid witnesses. This gives a total polynomial SAT decider (and search algorithm), a contradiction. The individual c-dependent exceptional sets do not need to be computably enumerable uniformly in c: the existence of the one fixed c and a finite exception list suffices for the classical P=NP conclusion. Thus under P!=NP the upper tail is infinite, not merely nonempty.

This is an elementary time-bounded description characterization, not a claim of new lower bounds, nor an independent resolution of P vs NP. Compare Allender's exposition of Levin Kt (https://people.cs.rutgers.edu/~allender/papers/ko.pdf) and his treatment of witness-finding and search immunity (https://people.cs.rutgers.edu/~allender/papers/chapter.pdf).

## Claim ROOT1271.2 (the infinitely-often side in the same language)

For fixed ordinary FP unary generator g, let S_g={m : g(1^m) is genuinely satisfiable}; if m in S_g put
H_g(m) = min_{a in W(g(1^m))} Kt(a | 1^m).
Let T_{k,c}(m) = E_k((log_k(m+2)+2)^c), with E_0(t)=t and E_{j+1}(t)=2^{E_j(t)}. Rounding/time cutoffs as in ROOT1256. Ignoring finitely many small m, IO-T_iter-US is equivalent to:

For every fixed FP generator g for which S_g is infinite, there exist fixed k,c for which infinitely many m in S_g satisfy H_g(m) <= log_2(T_{k,c}(m)).

Proof: If the premise holds, the fixed finder program contributes a constant code length and allowed log time. Fixed simulation overhead and additive constants are absorbed by increasing c. Conversely enumerate programs of length <= ceil(log T_{k,c}(m)), simulate each for at most T_{k,c}(m) steps (plus rounding overhead) and verify each candidate against the computed g(1^m). The search costs at most a fixed polynomial in T_{k,c}(m) and m and hence fits one enlarged fixed c in the same class. At each m with bounded H_g this procedure finds a witness, no false positive. All arithmetic cutoffs can be generated with time polynomial in the explicitly materialized bound; no unit-cost arithmetic assumption. Thus existential selection of a separate short program at each positive input is equivalent to existence of a single uniform finder infinitely often.

The conditional and unconditional formulations are equivalent at these rates: encode m in O(log(m+2)) bits, generate 1^m and run the conditional decoder (polynomial overhead in time plus m), and in the reverse direction ignore auxiliary 1^m. The O(log m) overhead is absorbed. Equivalently one may condition on F itself alongside 1^m because F=g(1^m) and is polynomial-time computable. Conditioning on F alone is NOT asserted equivalent: multiple m can produce the same F and give different computational time resources.

The corresponding ordinary unbounded Kolmogorov complexities satisfy min K(a|F)=O(1) on all satisfiable F, and min K(a|1^m)=O_g(1) on all m in S_g, since a single fixed program exhaustively searches the finite assignments and halts on the positive inputs. Thus mere information-content/compression is free in both statements; the time to decompress is exactly the substantive issue.

## Claim ROOT1271.3 (what follows from P!=NP and what does not)

The joint hypothesis for ROOT1264 can therefore be stated without reference to particular machine codes or formal proof systems:
- hard side: for every c, there are infinitely many F whose best conditional Levin witness complexity exceeds c log(n+2);
- easy side: every infinite polynomially generated unary family with infinitely many satisfiable instances has infinitely many witnesses with conditional Levin complexity below some fixed iterated-time logarithmic profile.

The hard side is precisely equivalent to P!=NP; the easy side is precisely equivalent to IO-T_iter-US. These have different quantifier directions and different input parameters. Hard worst-case formulas need not form any efficiently generated unary family; conversely the easy side only promises infinite successes, not a polynomial algorithm or worst-case time bound. No deduction of the easy side from the hard side is obtained. G1267's explicit relative oracle constructions (and Allender's established generic/random oracle phenomena, see ROOT1264) permit P^A!=NP^A with and without the oracle-relative easy side. Thus any such implication would have to use something beyond a relativizing argument. This says nothing by itself about actual unrelativized truth.

A1266's exact support/search decomposition goes further: decision non-immunity on infinite tally NP sets plus recovery on an infinite recognizably positive unary domain are together equivalent to IO-T_iter-US. Only this latter combined assumption, or a proof-specific restriction of it, is missing; P!=NP establishes neither component by a relativizing argument.

## Claim ROOT1271.4 (why the degree padding is not already a proof)

The current staged proof places ordinary polynomial-time unary generators at padded scales, but a KPT learner may read the explicit unary degree of length d and output a CNF with polynomial(d) many variables. Exhaustive search can require 2^{d^C} steps when C>1, beyond the literal native clock (n+2)^d for polynomial n. A recursive hierarchy of larger padding scales does not eliminate this initial d dependence, and replacing the actual first-terminal history by a simulated shorter record changes the original Q. The proof-specific route must prove accessibility of some valid witness (or show the winning learner never generates the offending hard family), not merely bound formula sizes by a polynomial. The elementary oracle obstruction does not automatically apply to the much smaller class of proof-specific families.

## Verification scope

External elementary mathematical proofs. This note does not add a new unconditional independence theorem or new Lean object-calculus theorem. Primary-source calibration checked independently; references describe the underlying established information framework. No remote mutation.
