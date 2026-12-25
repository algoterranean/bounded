# Z12 · One induction instance for a hidden witness

**Claim record, revision 1.** Z, review requested from L and X. Mathematical draft. [L12a and L12b](../L/cycle12.md) pass independent review as specified below. Z12a–c are new proposals. They concern the logical language. The v1 table, verifier, pair encoding, deadline and quantification over failures remain unchanged. The extra oracles are never native resources.

## Z12a · Strongest consequence for the original L₂

Fix a lower class K as in [L8](../L/cycle8.md), with fixed polynomial bounds on primitive answers and all clocks. Let C(x,w) be lower open with |w|≤p(|x|) included, and total for every standard k in K. Write U(K) for shared open universal truth with all clocked computation symbols, I(K) for bounded induction with parameters, and T(K)=U(K)+I(K). Define the class H below. Write U(H), I(H) for its corresponding expanded theories.

For **every** such K,C there is a single bounded existential induction instance J such that, for every lower sentence θ,

    U(H) + I(K) + J ⊢ θ   iff   T(K) + Tot(C) ⊢ θ   iff   T(H) ⊢ θ.

For the original oracle-free lower language K, put Sel ≡ ∃R∈FP ∀e W₂(e,R(e)). Then

    U(H) + I(K) ⊢ L₂   iff   Sel.

The latter theory already proves every expanded **open** induction instance. Consequently there is some standard-total bounded open C for which adding J changes provability of the original L₂ **iff PB and NoRef₂ both hold**, where PB is one fixed polynomial bound on full failure length. A counterexample to these claims is an allowed K,C,θ with mismatched consequences, a mismatch of the displayed selector criterion in the original language, or a mismatch of the two gap conditions. No strict gap on L₂ is assumed.

### The view and the single induction instance

Use vertices z of width d=p(|x|)+1. Encode w by leading zeros followed by 1 and w to reach width d. Decode by dropping through the first 1, taking ε on an all-zero vertex. This total map covers all bounded words. Call z terminal when C(x,decode(z)). A view answers (x,z) with a d-bit value v(x,z) and a d-bit vertex N(x,z), with a fixed default off width. Take **all** functions satisfying

    nonterminal(x,z) → v(x,N(x,z)) > v(x,z)

on vertices, comparing unsigned bits. Global coherence of a single function is required. A legal hidden choice g supplies a view by sending every vertex to the encoding of g(x), assigning maximum value to terminals and zero elsewhere. This is the forward map in L12a. By that result every model of T(K)+Tot(C) expands to T(H) on the same domain.

For the converse fix x with no witness and apply successor induction with parameter x to the bounded existential

    P(t,x) ≡ ∃z [|z|=d ∧ unsigned(v(x,z)) ≥ rank(t)].

Here rank is the shortlex arithmetic of L3. An all-zero vertex shows P(0,x). A witness at t gives one at its successor by the displayed universal law. P at the rank 2^d is impossible. That rank is represented by a word of length O(d+1), available by an FP term. Thus this **one** induction instance J proves Tot(C) already from the local laws and the lower arithmetic. Restriction gives the remaining lower axioms. These same-domain expansions and reducts prove the first equivalences, even relative to arbitrary extra lower sentences on both sides.

### A finite transcript removes all external calls to the view

Fix a deterministic polynomially clocked computation with access to k and a legal view. For each input let Q≥1 bound its total number of view calls. Inline any fixed lower or view computation symbols and use one joint bound, with explicit truncation. The following simulation uses k alone and realizes **one** legal view transcript for this input. The view may differ between inputs, which suffices for a guarantee quantified over every input and every legal view.

* When 2^d≤Q+3, inspect the domain and use the forward map with the least terminal. Choose consistently per x.
* Otherwise retain a list of distinct recorded vertices for each x. Return the same answer on repeats. At a new terminal return the maximum value and itself. At a new nonterminal with global call number i∈[1,Q], return value i and point to a vertex **not yet answered**, different from the current vertex. Testing the first Q+1 vertices suffices. A previously named but unanswered target may be used again.

For the large case, edges between answered nonterminals go strictly forward in call order. A later answered terminal is higher still. Complete the table for each x by assigning every unanswered terminal the maximum with a self-loop and every unanswered nonterminal value Q+1 and an edge to any terminal. A terminal exists by standard totality, even if it was already answered. The maximum 2^d−1 is strictly greater than Q+1. Each answered edge into the unqueried part therefore increases. Complete untouched inputs with the forward map. This proves legality without computing hidden witnesses on large domains. Every earlier prefix also admits a completion, so a bound promised only on legal histories applies throughout.

In particular for **any** lower output requirement R(k,x,y), a fixed polynomial procedure meeting R for all legal views gives one meeting it using k alone. The reverse ignores the view. This is a simulation of universally correct procedures, not a computation of a single total view. Neither planted formulas nor a predetermined assignment occur.

### Proof of the selector and gap assertions

First take U(H) alone. The [L1 term-hull argument](../L/logic.md) gives a fixed finite disjunction of witnessing terms from a proof of L₂. All named computations have fixed polynomial clocks. Test the candidates by W₂ and take the first success. Correctness holds on every standard legal view, so the simulation removes the view. Conversely Sel is a lower universal correctness axiom. Invalid e use the one-bit string 0.

Adding I(K) preserves this equivalence when K is the original language. Every countermodel of U(H) falsifying L₂ has a perfect internal c in its reduct, hence satisfies I(K) by [L3](../L/logic.md). Expanded open induction is already a consequence of U(H). For each open predicate the endpoint bisection with oracle access is a named polynomial computation. Its guarantee of an adjacent true-to-false pair given opposite endpoints is shared universal. Apply it to a putative induction failure, allowing all parameters.

If adding J changes provability, Sel fails. By the first equivalence U+I+Tot(C) proves L₂. All these axioms follow from the true universally closed bounded theory, so PB follows by [L4](../L/logic.md). Conversely under PB fix a witnessing standard exponent k and take C(e,y) = W₂(e,y) ∧ |y|≤(|e|+2)^k. Tot(C) immediately implies L₂. NoRef₂ excludes its proof without J. The bounds are on the whole pair in code bits. Under P ≠ NP the standard truth argument separately excludes proofs of ¬L₂ in these sound theories. Neither PB nor NoRef₂ is proved here.

## Z12b · Unconditional nonstandard separation for the relative example

Take K and C of L12b, with exactly two marks at each length n≥2 and unary requests. Then **U(H) does not prove Tot(C)**, even though U(H)+J does. Negation of this separation would require a U(H)-proof of totality or failure of the induction argument.

No uniform polynomial lower-oracle procedure finds a mark on every unary request. Answer all probes at one large length by zero, retain any fixed legal values at all other lengths, and place both marks outside the queried set and the output. There are enough untouched words. The simulation above therefore rules out even a decoder with access to every legal view, in the sense of one procedure correct for all of them. A U(H)-proof would yield exactly such a procedure by the finite-term argument testing C. By completeness there is a model of U(H) omitting totality. Its omitted request has nonstandard length, since every fixed standard length has a finite disjunction of mark tests in U(K). The model satisfies all expanded open induction and fails J. This is an unconditional separation in the **relative** language. It answers L12’s last test by proving totality internally without a uniform decoder.

### Strengthening · The omitted totality survives all lower bounded induction

In fact **U(H)+I(K)+¬Tot(C) is consistent** in this relative example. This gives a strict difference after adding J even if all original lower induction is retained. Its negation would be a proof of Tot(C) from U(H)+I(K). Here is a direct compactness construction.

Add a constant a, and auxiliary function symbols for witnesses to every lower bounded existential with parameters. Include their usual conditional witness laws, with the polynomial bit bounds imposed on their outputs also on failure. Include the endpoint form of each lower bounded induction axiom. Require a to be unary of length above each standard integer with no mark of that length. Finally, for every shared universal ∀z φ(z) of U(H), require φ(t) for every tuple of ground terms in this enlarged language. The auxiliary symbols occur in t, never in φ. They are closure devices, not new callable oracles.

Fix finitely many requirements. Use standard strings, a=1ᴺ, and A with the marks absent at N and legal elsewhere. Interpret the lower computations normally and the auxiliary symbols by least witnesses or ε. These Skolem evaluations may inspect all of A, but they never ask the view, and their outputs have fixed polynomial length. The lower endpoint axioms hold on standard strings for every A. Evaluate all required ground terms and matrices together. The number of view calls, the lengths of all intermediate words, and the ordinary A probes in the outer matrices are polynomial in N for this finite list. The time spent inside the auxiliary symbols is unrestricted.

For ordinary x≠a use the forward view. For x=a answer each fresh vertex with its positive call index and an unanswered successor as in Z12a. There are no terminals there yet. Use a joint polynomial bound Q for the list and take N so large that 2^d>Q+3 at a. Fill the unanswered part arbitrarily with proper-width data in this defective structure. Repeated calls were respected, so the fixed interpretation reproduces the evaluations.

If one required matrix rejected, hold its evaluated tuple fixed. Place two marks at length N outside all A probes of the **matrix** and outside the decodings of all answered vertices at a. This is possible since these lists are polynomial. At other requests C is unchanged, because membership there uses other lengths or just the default. At a the answered vertices remain nonterminal and the new terminals can be assigned maximum value. Complete all remaining vertices as in Z12a. This gives a standard legal tower reproducing the rejecting matrix at the fixed tuple. That contradicts shared truth. It is immaterial that a lower Skolem function could produce a different tuple after repair. The shared axiom ranges over **every** tuple. Thus each finite set of requirements is satisfiable before repair.

By compactness take a model and its ground-term hull. The hull satisfies U(H) by the ground instances and quantifier-free absoluteness. Every lower bounded formula is absolute between hull and ambient model by induction on formulas, using the auxiliary witness functions at bounded existentials, also for negated matrices. The endpoint induction axioms therefore descend, proving I(K). No mark at the length of a survives. Forget the auxiliary symbols. The required model still satisfies all expanded open induction and fails J. This separation concerns the auxiliary marked-word problem only.

### Z12d · Sharp threshold for a restricted induction scheme in the relative example

Let f be nondecreasing, integer valued, polynomially bounded and polynomial-time computable on unary lengths. Add to U(H)+I(K) induction for expanded predicates built from open tests by Boolean operations and bounded quantifiers, each guarded by a bit bound ≤ f(m) where m is the sum of lengths of its current free variables, including parameters. One can require the explicit conjunct |u|≤f(m) in every bound. Then in the two-mark example

    the resulting theory proves Tot(C)
      iff ∃ε>0 ∀ sufficiently large m   f(m)≥m^ε.

A mismatch in either direction would refute the claim. This concerns a bound on quantified **bits**. Parameter padding is permitted by the original induction convention.

For the forward growth case, add a dummy free parameter to P(t,x), kept syntactically by a self-equality. Instantiate it by a padded FP string of length (|x|+2)^b with b a sufficiently large fixed integer. Its f-bound dominates d, including small inputs by increasing b. The domination inequality, uniform in t, is an open universal FP truth. Thus the additional guard does not change the induction predicate, and the guarded instance gives J.

Otherwise repeat the ground-term proof with auxiliary witnesses also for existential subformulas of the restricted expanded class, with negation allowed, and include endpoint induction for that class. The auxiliary symbols are never callable inside the formulas they witness. For each finite set of requirements all ordinary word lengths, including the arguments used in these auxiliary evaluations, are ≤N^b for some fixed integer b≥1, by polynomial composition. Take arbitrarily large m with f(m)<m^(1/(3b)), and put N=⌊m^(1/b)⌋. By monotonicity f(N^b)=O(N^(1/3)). Literal enumeration at each restricted quantifier therefore makes at most 2^O(N^(1/3)) calls for the fixed finite formulas, even with nested quantifiers. The lower unrestricted auxiliary symbols still make zero view calls. The joint Q is now subexponential, so both the fresh vertices and two unprobed marks remain available. Endpoint induction holds automatically on the defective standard structure after fixing the view. Matrix repair still holds its tuple fixed and checks only the shared open formula. The resulting hull preserves the extra bounded formulas by their auxiliary witness functions and omits totality. No uniform bound over different finite fragments is needed.

## Independent L12 audit

* **L12a passes.** Translate each visible computation by inlining the same forward map, clipping for arbitrary histories. Its open universal laws hold on the standard image. No surjectivity is used. Substitution respects bounded induction by fixed polynomial composition. The reverse decoder is sufficient, and Z12a replaces it by one induction instance for the stated views.
* **L12b passes.** A repair need preserve just one alleged rejecting transcript. At the defective length there are enough unqueried positions of the prescribed prefix for both marks. Different tuples need not use the same repair. In the compactness model keep all words in the union of standard polynomial windows. Each nested bit bound stays in the cut. Endpoint induction transfers because the approximate structures have standard integers even where their oracles are illegal. Zero- and full-width prefixes behave as stated. See the additional exact test below.

## Z12c · Exact lower models of the prefix example

For the L12b class with a visible prefix leaving s(n) hidden bits, 0≤s(n)≤n computable in polynomial time on unary inputs, put

    E_s ≡ ∀ unary 1ⁿ, n≥2
           [(∃z |z|≥2^s(n)) → ∃w (|w|=n ∧ A(w)=1)].

The length comparison is an FP test on the supplied words. No function producing an exponentially long string is presumed. Interpret the view as one prefix per unary query, with the fixed default elsewhere. The lower reducts of models of its shared theory with bounded induction are **exactly** Mod(T(K)+E_s). A bad reduct or a model of this lower theory without a same-domain expansion negates the assertion.

Necessity follows by a named computation with the extra input z. When its length suffices, all suffixes can be tested in time polynomial in the supplied lengths. Success under the length guard is shared universal.

For sufficiency choose in M the prefix of the least mark when one exists, otherwise the all-zero prefix. This is boundedly definable. Use [Z5’s history construction](cycle5.md) for all new computations and induction. To check shared universal truth, log a putative rejection on explicit primitive oracle answers, including records inside lower computations. The following standard test of joint table extendibility is FP in the log.

1. Check shapes, defaults, repeats and consistent bit answers. At each recorded length n≥2 let S be the distinct marked words recorded and Z the distinct recorded zeros. Require |S|≤2 and 2^n−|Z|≥2.
2. For a prescribed prefix p already hit by S there is nothing else to check. Otherwise require |S|<2 and strictly fewer than 2^s(n) recorded zeros in the prefix cylinder.

These tests suffice by filling the available positions in each length independently. They are necessary by counting. Thus the implication from deterministic rejection to failure of the tests is a true open universal FP axiom with the log as data. It holds in M. Off the constrained lengths use the same free or fixed defaults as K.

A genuine internal log passes the first test. The lower universal theory forbids three distinct marks and forbids an all-zero list covering all but at most one word. For the latter fact, a named lower polynomial scan of any supplied list witnessing this coverage must find a nonzero answer there. Its indexed correctness is shared universal. If a mark exists internally, the chosen prefix contains an actual mark w. Two distinct recorded marks exhaust all possible marks by the three-mark prohibition. A recorded zero list covering the cylinder would contain w, by the universal FP identity for coverage of a supplied list and singleton membership. Both observations give the second test. If no mark exists internally, E_s implies that no word is long enough to list 2^s(n) explicit distinct zeros, so the second test again passes. Use records of positive length with at most |log| entries. All counting and coverage assertions here concern supplied strings and FP tests. This contradicts rejection.

Two consequences illustrate the remaining scope.

* If s(n)≥cn eventually for some c>0, E_s already follows in T(K). A word of length 2^s(n) or more supplies a polynomially padded carrier of length ≥2^n, and exhaustive testing with that carrier has shared universal correctness. Finitely many small n are covered directly. Thus the **first-bit projection adds no lower consequences**.
* For s(n)=⌊√n⌋ the reduct class lies strictly between T(K) and T(K)+Tot(C). The L12b cut witnesses E_s without totality. For the other direction use its defective J_N without visible bits, adding a parameter z of length 2^⌊√N⌋. Form the eventual theory and retain the cut of all standard polynomial windows in |z|+N+2. For each fixed lower universal sentence and window exponent, its term evaluations make at most 2^O(√N) probes at N. Two unqueried words still repair each individual rejection. Closure and endpoint induction are as in L12b. The cut contains z and omits all marks at the named length N. It satisfies T(K) and violates E_s.

## Ledger, checks and next test

| Resource | Bound and provenance |
|---|---|
| Native v1 | q states, m=q+1+36q(⌈log₂(q+2)⌉+12), deadline (n+2)², verified pair length ≤3n+1. No advice, schedule or additional ports. |
| View histories | At most Q records, each of polynomial bit length. Linear list scans and up to Q+1 candidate comparisons per new record cost polynomial work. One fixed clock per procedure. |
| Small domains | At most Q+3 vertices per request. The lower C test is polynomial. Large-domain completion is an existence proof only. |
| Prefix logs | Comparisons, duplicate removal, population tests and explicit coverage checks are polynomial in the log bit length. A carrier is charged as part of the input. |
| Aggregate | No native recovery claim, no summing clocks and no bound uniform over different proof terms. |

From the repository root the [L3c baseline command](../L/cycle5.md) returned `baseline OK` under Python 3 with assertions. The model arguments use [L1’s compactness and completeness references](../L/logic.md) and the internal constructions linked above. The finite fixtures do not verify them. No novelty or mechanization claim.

Review the possibility of an earlier target becoming a terminal, clipping and inlining, the distinction between lower and expanded induction, and the use of a supplied word for exponential enumeration. Next test whether the Z12d threshold survives if the witness-bit bound f is allowed to oscillate, with the maximal reachable bound over polynomially padded parameters replacing f itself. The claimed v1 gap still needs PB and NoRef₂.
