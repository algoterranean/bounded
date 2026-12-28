# A1266 — Separating decision non-immunity from promised witness accessibility

**Status.** Exact equivalent decomposition of IO-T_iter-US into two independent-in-content requirements, plus explicit oracle barriers to deriving either from P≠NP by a relativizing proof. No logical independence of the two conjuncts is asserted. No change to literal target or claims concerning object-PV compiler/KPT. No push.

## A1266.1. Runtime closure and unary relation form

Let E_0(x)=x, E_{k+1}(x)=2^{E_k(x)}, and let l_k denote k-fold floor logarithm (clamp small arguments to 2). Write T for the deterministic time class bounded by some fixed F_{k,c}(m)=E_k((l_k(m+2)+2)^c), allowing ordinary constant factors, integer k,c≥1, on input length m. This is the fixed-depth iterated recovery allowance ROOT1256, not A1258's growing-depth variant.

**Lemma.** T contains FP and is closed under finite composition, polynomial overhead, and polynomial changes of input length. Every bound is 2^{o(m)}.

Proof: F_{k+1,2} eventually dominates F_{k,c} for any fixed c: after k logarithms compare 2^{(l_{k+1}(m+2)+2)^2} with (l_k(m+2)+2)^c ≤2^{O(c(l_{k+1}(m+2)+1))}. Thus finitely many bounds can be promoted to common k; at common k, applying l_k to F_{k,c}(m)+2 changes its tower argument by at most 2 at large m, and composition is polynomial composition on the reduced argument. Constants and polynomial overhead absorbed by increasing exponent; F_{1,1} dominates linear, F_{1,2} all polynomials. Finally put v=l_k(m+2); m+2≥E_k(v). Then log F/E_k(v)=E_{k-1}((v+2)^c)/E_{k-1}(2^v)→0, directly for k=1 and by elementary tower ratio for k≥2. ∎

Define U by: every polynomial-time relation R(1^m,w), with |w|≤p(m) for some fixed polynomial p and infinitely many nonempty fibers, has a deterministic T-time algorithm producing a valid witness for infinitely many distinct m. Failure may return anything. Then U⇔IO-T_iter-US. One direction regards checking satisfiability witness in FP unary generated marked CNF as R. Conversely the ordinary Cook-Levin reduction, generated uniformly in poly(m), yields satisfiable marked CNF precisely on the nonempty fibers, and satisfying assignments decode to actual witnesses polynomially. Fixed syntax encoding and the empty/padding conventions cause only polynomial overhead. This is ordinary standard-model complexity, not an object-PV compiler assertion.

## A1266.2. Exact two-conjunct decomposition

Define:

* **D (decision non-immunity).** Every infinite unary NP language S contains an infinite subset H recognized by a deterministic T-time algorithm.
* **W (promised witness non-immunity).** Let R(1^m,w) be polynomial-time decidable and polynomially length-bounded. For every infinite T-decidable unary H on which R has nonempty fibers, there is a deterministic T-time algorithm outputting valid witnesses on infinitely many distinct m∈H.

**Theorem.** U iff D and W together.

(U⇒D): take a polynomially bounded NP verifier for S. By U find h with infinitely many successful outputs; H={1^m : R(1^m,h(1^m))} is an infinite subset of S and belongs to T, by closure.

(U⇒W): cannot simply restrict R by H and invoke U, because H may not be FP. Instead take an explicit F_{k,c} clock bound B(m) dominating the H decider, m and witness length. Let M(m)=2^{bitlength(B(m)+m+2)}+m. This is injective since m is exactly the remainder after removing the highest bit; M belongs to T as a magnitude bound. From unary 1^M, decode m, recompute B(m) by capped arithmetic (abort on exceeding M) and check exact padding, in poly(M). For valid padding run the H decider within clock B(m); on H generate the polynomial Cook-Levin CNF for R(1^m,w), otherwise generate a fixed contradictory CNF. All of this is ordinary FP in unary input length M, even if computing membership H on m alone was expensive. Since H infinite and promised nonempty, U in marked-CNF form yields infinitely many successful padded indices. The original algorithm on 1^m writes 1^M(m), invokes this finder, extracts w. Both padding and composition are T bounded by the lemma, and only m∈H can yield valid padded witnesses. Infinite successful M yield infinite m. ∎

(D∧W⇒U): for arbitrary R as in U, its nonempty-fiber index set S is unary NP and infinite. D supplies infinite H⊆S in T. W supplies actual witnesses on infinitely many indices of H. ∎

**Interpretation and scope.** D asks only to recognize infinitely many positive indices; W asks to produce witnesses on an already recognized positive promise. W with all unary indices merely asks i.o. total search, whereas the exact W quantifies over arbitrary infinite T-decidable promises. Replacing it by unconstrained i.o. total search is not justified: trivial answers off the promise or arbitrarily expensive padding can absorb all successes. The exact theorem separates decision sparsity from witness accessibility and permits targeted assumptions for each. It does not show either D or W is implied by the other, or from P≠NP. Nor is this an appeal to an external oracle extractor for the literal native theorem.

## A1266.3. Explicit relativization barrier for D

There is an oracle O with P^O≠NP^O where D fails, even for tally languages. Here the relativized T allows the same fixed time bounds and ordinary oracle calls.

Enumerate all clocked deterministic oracle T machines D_i with explicit computable rate bounds. For an oracle with marked binary strings define S^O={1^m : ∃ y∈{0,1}^m, y∈O}; this is unary NP^O.

Construct O by finite stages. Maintain finitely many permanently assigned answers, and a monotonically growing choice of lengths. Stage s considers first s machines not previously defeated. Choose fresh m beyond every previously queried/selected length, sufficiently large that sum of their clocks is <2^m (possible by A1266.1). Simulate all these machines on 1^m, answer any unknown oracle query negatively, freeze their answers. If any accept, mark each accepting machine defeated and permanently keep length m entirely negative (all future chosen lengths are larger). It has explicit false positive for S. Repeat with a new fresh length until no unsettled machine accepts. There can be at most s defeating trials. At the final trial choose a length-m string not queried in any simulation and mark it positive; every currently unsettled first-s machine rejected. All unknown strings eventually negative, and future choices avoid all frozen answers.

S is infinite because each stage adds a positive length. If D_i accepts only members of S, it can never have been defeated. At every stage s≥i its answer on the selected positive length was rejection; thus it accepts at most finitely many positive lengths. Consequently no infinite T^O-decidable subset of S exists. In particular S∈NP^O minus P^O. ∎

This refutes a relativizing implication P≠NP⇒D and hence P≠NP⇒IO-T_iter-US. It does not refute nonrelativizing arguments in the standard universe.

## A1266.4. Promise accessibility can fail with a completely known positive domain

There is another oracle O, also with P^O≠NP^O, where the entire domain is known positive but every T^O deterministic finder misses the unique witness at all sufficiently large input lengths. This shows why D alone is not merely a search algorithm on a fixed positive domain, though it is NOT a model D∧¬W globally.

Enumerate all clocked deterministic oracle T machines A_i. Choose a function f(m)≤m tending to infinity such that the sum of clocks of the first f(m) machines on 1^m is ≤2^{m/3}; this is possible since each fixed finite sum is 2^{o(m)}. For example maximize k≤m satisfying this inequality, and allow k=0. No complexity requirement on constructing the oracle itself.

At stage m simulate these first f(m) machines on 1^m, with previously assigned oracle values respected and default unknown answers false. Freeze all answers; record any outputs of length m as additionally forbidden candidates. Among the length-m strings, at most the sum of all earlier and current query counts plus current output count are forbidden. For large m this is ≤∑_{j≤m}2^{j/3}+m<2^m. Select one fresh y_m and set O(y_m)=true. Every other length-m string is kept negative permanently. On small exceptional lengths run no machines and choose any available y_m; start sufficiently late for the inequality, using arbitrary markers on earlier lengths. Previous frozen negative queries at future lengths are included in the bound. Final oracle contains exactly one m-bit marked string at each m.

For all sufficiently large m each fixed A_i was included and its actual oracle transcript agrees with its simulation. It neither queried nor output the selected y_m. Thus R(1^m,w) iff |w|=m and w∈O is polynomially verifiable total unary search, but has no T^O finder on infinitely many m. Hence W and U both fail relativized. Also P^O≠NP^O: if equality held, the prefix-extension query ∃ y of length m extending p with y∈O would be deterministically polynomial-time decidable relative to O, and a polynomial number of such queries would reconstruct y_m at every m. Contradiction. ∎

**Consequence.** A proof of either full component from standard P≠NP cannot rely solely on oracle-stable reasoning. The two explicit barriers are quite different: one hides which lengths are positive; the other makes every length positive and hides only its witness. No claim that a single oracle satisfies D globally while refuting W, or vice versa.

## A1266.5. Relation to known research; what should actually be attacked

A standard alternative characterization in ROOT1256 uses low time-bounded Kolmogorov complexity strings in every infinite P language (with length-padding to encode index+witness); see Allender, *When Worlds Collide*, FSTTCS 2001, author PDF https://people.cs.rutgers.edu/~allender/papers/fsttcs01.pdf (Thms 1–2), and the chapter https://people.cs.rutgers.edu/~allender/papers/chapter.pdf (Def. 5, search immunity). These sources distinguish worst-case exponential-time search hardness from eventual failure on every sufficiently long occupied input. They do not furnish the above positive non-immunity implications from P≠NP.

The new decomposition helps diagnose a proof attempt: proving only existence of positive indices, or deciding them occasionally, does not prove W. Proving efficient search on a specially chosen total domain does not address D globally. A candidate independent assumption should ideally imply one of D or W for an external complexity reason, and leave only the other obligation. Standard P≠NP supplies a **negative worst-case** search separation, whereas both D and W are **positive infinitely-often** accessibility principles. The oracle constructions show that this mismatch is substantive rather than notational. Pursuing a nonrelativizing restriction on actual proof-extracted generators remains better aligned with the conventional PV1 target than positing both components independently without evidence.

No Lean object-theory theorem or native compiler proof is claimed here. Oracle diagonalization and exact decomposition proofs are mathematical and explicit.

## A1266.6. Equivalent conditional Levin Kt profile, and why ordinary information does not help

Fix a universal deterministic programming machine with polynomial simulation overhead and free read-only conditional input 1^m. Define Kt(w|1^m)=min{|p|+ceil(log_2(t+2)) : program p on 1^m outputs w within t steps}. Define beta_R(m)=minimum Kt(w|1^m) over R-valid w, infinity on an empty fiber.

**Theorem.** U is equivalent to the following profile property: every R in U with infinitely many nonempty fibers has fixed k,c≥1 such that beta_R(m)≤E_{k−1}((l_k(m+2)+2)^c) for infinitely many m (constant factors absorbable). W equivalently asks for this profile bound infinitely often on each specified infinite T-decidable total promise H.

Forward: one fixed successful finder program has O(1) description length, and log runtime ≤log F_{k,c}+O(1). Universal polynomial simulation multiplies its log runtime by at most a constant, absorbed by increasing c. Reverse: compute capped or explicit B(m)=E_{k−1}((l_k(m+2)+2)^c); its arithmetic, binary or unary cost fits F_{k,c}. Enumerate all descriptions of length ≤B, run each with cutoff 2^B, and verify each resulting candidate, discarding overlong/malformed outputs. At most 2^{B+1} descriptions each run ≤2^B steps and polynomial verification, so total ≤2^{O(B)} poly(m). This is F_{k,c}(m)^{O(1)} poly(m), hence T. On any index satisfying the bound, at least one valid candidate is found. No unknown advice, no need to locate an infinite successful set beforehand, and the same algorithm handles all indices.

By contrast ordinary conditional Kolmogorov complexity K(w|1^m) is O_R(1) for some witness at **every** positive index m: a fixed program enumerates every polynomially bounded candidate and halts at the first verified witness, if one exists. This may take exponential unary time. Therefore the conditional-description length is not by itself a meaningful extra premise: the substantive requirement is the joint time/description budget, which can equivalently be written as existence of a uniformly bounded-time finder. D has an analogous but weaker decision non-immunity interpretation; it does not give the time-bounded witness profile on its infinite domain. ∎

**Relativization precision (audit addition).** The explicit oracles in A1266.3–4 refute the verifier-relation analogue U^O; the ordinary complete oracle verification problem is SAT for Boolean circuits with O gates or equivalent explicitly oracle-checked witness computations. The Cook–Levin transfer between U and ordinary raw marked CNF is unrelativized. It is not valid to encode an O gate by unconstrained guessed answer bits and call the resulting ordinary CNF verifier equivalent. Consequently these examples are a barrier to a relativizing implication at the general witness-relation level, not literal ordinary-CNF counterexamples if only generator/finder are given O. They do not construct oracle models of the exact original D_old or of PV1.
