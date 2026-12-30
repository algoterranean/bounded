# Z2739 — Exact LogLog cut realization, window criterion, and fixed-exterior compactness trap

**Priority:** direct original Oliveira independence work, following Z2731's review of Chen–Rothblum–Tell (CRT), [ECCC TR24-116 rev. 1](https://eccc.weizmann.ac.il/report/2024/116/revision/1/), §§4.2, Thms. 1.5 and 4.8. No BRCP variants, no new source-immune or optimum proof-system assumption. This cycle materially strengthens an earlier illustrative cutoff obstruction: it constructs genuine bounded-arithmetic models with prescribed LogLog cuts and gives an iff for the relevant fixed-verifier standard windows. The positive ordinary independence theorem remains conditional on an additional payment consistency fact.

## 1. Exact prescribed LogLog theorem

Use the usual binary bit length ℓ(x), with ℓ(0)=0; d(x)=ℓ(ℓ(x)). Interpret actual standard polynomial-time function symbols via their standard arithmetic definitions in a model M of true arithmetic, expanded definitionally (or choose M elementary equivalent to the correctly expanded standard structure). Let J be an **external** downward-closed cut of the numerical sort of M, containing all standard natural numbers, closed under addition. Define the genuine full initial numerical cut

    K_J = { x∈M : d(x)∈J }.

**Theorem.** K_J with restricted actual L_PV functions is a model of S₂¹ plus all true universal-open LPV sentences, and its actual LogLog values are precisely J. This holds for arbitrary such J, not just multiplicatively or polynomially closed J.

**Proof.**

- d is monotone, hence K_J is initial and contains standard numbers.
- For each fixed FP symbol f of fixed arity, there is standard c with its output bit length bounded by (max_i ℓ(x_i)+2)^c. Constants and extra additive factors are absorbed in a larger fixed c. This same first-order arithmetic bound holds in M by true arithmetic. For ordinary bit length,
  d(f(x)) ≤ c(max_i d(x_i)+1)+1.
  Indeed ℓ(x_i)<2^{d(x_i)}; hence max_i ℓ(x_i)+2≤2^{max_i d(x_i)+1}, and taking bit length of the polynomial bound gives the displayed inequality. Since J is downward and closed under standard multiples and addition, K_J is closed under actual FP symbols. The Lean endpoint `double_length_poly` is the unary/max version; finite arity follows by choosing a maximum. 
- Bounded LPV formulas with old parameters are absolute between K_J and M: evaluation of terms remains old by FP closure, and every element below an old numeric bound belongs to K_J. M satisfies S₂¹; if a fixed PIND instance failed at old t in K_J, its bounded premise and counterexample would contradict the corresponding bounded PIND-up-to-t consequence in M (halved predecessors and all smaller values remain old; the bounded formula is absolute). Thus K_J satisfies S₂¹. True universal-open LPV sentences restrict automatically. This is the standard bounded-absoluteness argument, not full elementary substructure or arbitrary formula transfer.
- If n is a LogLog value in K_J, then n=d(x) for some x∈K_J, so n∈J by definition. Conversely for every n>0 in J take in M
  x=2^{2^{n-1}-1}.
  Its literal bit length is 2^{n-1}, hence d(x)=n. Therefore x∈K_J. At n=0 use x=0. Since n≤x except trivial endpoints, n itself is old. This explicit exponent is constructed only in the ambient true-arithmetic model, not claimed FP in n or paid in a weak theory without the ambient exponent. The actual double-length marker calculation is checked in Lean (`marker_exact`, `marker_surjective`, `exact_loglog`).

**Additional useful payment:** if n∈J and an actual trace, assignment or certificate word Y has bit length at most 2^{cn+b} for fixed standard c,b, then d(Y)≤cn+b+1∈J, so Y∈K_J. Thus exponential physical simulation traces at LogLog length **are old in K_J**, including exhaustive fixed linear-space TAUT simulation when its actual bounded trace size is exp(O(n)). This is stronger than mere closure under polynomial output length and pays CRT's precise restricted simulations. It does not pay exp(n^k) for arbitrary k when J is only additive. Standard literal framing and actual formula truth/Val translation must be checked for the specific exhaustive machine chosen. No arbitrary PSPACE exponential-space simulation is supplied.

### Exact finite-power failures in actual arithmetic

Fix nonstandard a>2 and any exterior integer k≥1 in M. Set

    J_k = { n∈M : n ≤ C(a+2)^k for some standard integer C≥1 }.

This J_k is an initial additive cut, and the preceding theorem produces genuine K_{J_k}⊨S₂¹+true-universal PV. The exact payment (a+2)^k∈LogLog(K_{J_k}) holds. But (a+2)^(k+1) is not there: for each standard C, C<a+2, hence C(a+2)^k<(a+2)^(k+1). Even arbitrarily large exterior **finite** power guarantees do not force polynomial-core membership by structural bounded-arithmetic closure alone. These are actual models, not toy sequence analogies. They do not assert Tail correctness for an arbitrary CRT verifier.

Contrasting J_∞={n≤(a+2)^k for some standard k} is additive and polynomially closed, so a lies in its polynomial core. The exact boundary is additional model information, not an automatic feature of the LogLog marker.

## 2. Exact standard window characterization in full true-arithmetic cuts

Fix a standard verifier V, language whose fixed actual bounded membership algorithm is paid at LogLog length, and fixed physical certificate cap. Let Good_V(n) denote its exact (complete and sound) length-n correctness sentence, first-order arithmetical in n. For literal TAUT with actual accepted candidate proofs of polynomial bit length, Good_V(n) has the ordinary bounded assignments/membership meaning. When interpreting in K_J at n∈J all input, proof, and relevant simulation words are old by §1, with absolute bounded formulas; consequently Good_V(n) in M agrees with the literal LogLog interpretation in K_J. This hypothesis must be checked for the actual source if its simulation runs beyond exp(O(n)); here use exhaustive linearly-space TAUT algorithm.

For ease of integer endpoints write Tail_V(a) as correctness at every n∈LogLog with n≥a; the strict n>a convention is converted by shifting the anchors by one, and the exterior windows can harmlessly enlarge constants/exponents. Include a∈LogLog in Tail.

**Linear iff.** The following are equivalent:
(a) for every standard C≥1 and N there exists a standard a≥N such that Good_V(n) holds for every standard n∈[a,Ca];
(b) some M≻N and actual initial model K_J as in §1 has a nonstandard a∈J satisfying Tail_V(a).

(a)⇒(b): expand true arithmetic by a named a, all a>N for standard N, and all sentences ∀n∈[a,Ca] Good_V(n), for each standard C. Every finite subset realized in N by selecting largest requested C and N. Compactness gives M≻N with a nonstandard and all the windows internally good. Choose J={n:n≤Ca some standard C}; this is additive and downward closed. Every n∈J with n≥a is contained in a good interval. §1 gives literal bounded-arithmetic Tail.
(b)⇒(a): additive closure puts Ca in J for each standard C. Every internal n in [a,Ca] is therefore in J and satisfies Good_V(n) in M by the absoluteness above. By elementarity, for every exterior standard N the first-order existential assertion about a≥N and that interval holds in N.

**Polynomial-core iff.** Replace (a) by standard good intervals [a,(a+2)^k] for every exterior fixed k≥1 and N, and replace (b) by a nonstandard a lying in PolyCore(J)={a:∀ standard k, (a+2)^k∈J}. The proof is identical: use maximum k for finite satisfiability, and in (a)⇒(b) choose J_∞ as above. Conversely every paid interval is entirely in J by downward closure. In particular, relative to this actual *true-arithmetic full-cut* model class, this is an exact iff, not only a sufficient large-gap heuristic. Compactness and elementarity here are external mathematical theorems, not kernel-checked model theory.

### Concrete separation between the two window criteria (not a cryptographic counterexample)

Let a₀=4, a_{j+1}=a_j^4 and define Good(n) iff some j has a_j≤n≤a_j². This is ordinary decidable in polynomial time in the bit length of n: iterate repeated fourth powers, stopping when the current anchor exceeds n; each used multiplication has O(log n) bits up to a fixed factor, and the number of iterations O(log log n). All C have arbitrarily large good linear windows [a_j,Ca_j] by C≤a_j. But no a≥4 has a good cube window [a,(a+2)^3]. If a is already bad this is immediate; otherwise choose j with a∈[a_j,a_j²], the adjacent length a_j²+1 is bad (strictly below a_{j+1}), and belongs to [a,(a+2)^3]. The concrete inequality endpoints are formalized. This can be realized as exact length correctness of a genuine deterministic polynomial verifier of the empty language: accept an empty witness iff the input length is bad. It has no security and makes no complexity conjecture. Its purpose is to refute the *purely logical* inference of good polynomial windows from good linear windows, even for genuine arithmetic-definable ordinary verifier truth predicates.

Under the CRT assumption it is **not established** that either standard window property holds. CRT's bounded nonproof may instead give a model not derived from true arithmetic by a full initial cut, and its restricted positive model must not be silently treated as a full cut of true arithmetic.

## 3. Actual finite-exterior compactness trap in arbitrary source theories

Now let T be the intended source bounded-arithmetic theory, with the standard actual length/LPV semantics required for the Z2731 transfer. Do not assume true arithmetic. J^M is the internally definable LogLog cut in each model M (downward/additive when the actual operations supply that closure). Assume the specific literal Tail_V(a) source correctness and native neutral padding, paid fixed-degree proof cap, and standard machine interpretation/translation are sufficient for the Z2731 positive-model transfer whenever a lies in polynomial core I^M. In particular the target can be the actual fixed standard parameter-paid TAUT-verifier sentence

    D_{V,pad,d} := ∃p ∀F (
       TAUT(F) ↔ ∃π[ |π|≤(|F|+|p|+2)^d ∧ W(p,F,π)] ),

for a suitable once-fixed exterior d and one fixed W verifying V on the literal neutral padding of F given the represented old unary cutoff p. The cut H={x:ℓ(x)∈I^M} is initial, closed under standard FP, inherits S₂¹ from ambient S₂¹ by bounded absoluteness, and p and all physical proof bounds are paid; see Z2731. To reach the ordinary class sentence one still needs actual parameter/program compilation and standard equivalence (do not infer them from raw V correctness alone). The universal theorem transfer applies directly to T only if T is downward inherited by these cuts: e.g. T=S₂¹ plus true universal-open extension, or PV with its genuine local axioms. Arbitrary stronger T not automatically inherited.

**Compactness theorem.** The following are equivalent, without a true-arithmetic premise:
1. there is a model M⊨T with Tail_V(a) and a∈I^M;
2. for every single standard k≥1 there is a (possibly different) M_k⊨T with some cutoff a satisfying Tail_V(a) and (a+2)^k∈LogLog(M_k).

Indeed expand the language by a constant a, add T, Tail_V(a) and the countable scheme J((a+2)^k). Downward closure and monotone powers show that the largest k in any finite part implies every lower one. Compactness then realizes all the payments at the same a. Optional a>N for all standards can be added, provided (2) is formulated for every N as well. This is an actual model criterion for the same V, not a different verifier at each k.

**Fixed-power obstruction.** If the target ordinary parameter-paid sentence has no T-model (for example T proves its negation) and the cut transfer above is valid, then by contraposition there exists one fixed standard k with

    T ⊢ ∀a ( Tail_V(a) → ¬LogLog((a+2)^k) ).

Here LogLog is the first-order existential actual marker, and k denotes a standard finite numeral so the power is an actual fixed term. The exponent is independent of the chosen positive restricted model or cutoff, although it may depend on T and V. If only nonstandard cutoffs are permitted, the same compactness proof gives an additional fixed numeric threshold N in the implication. This is stronger than saying each model may have some missing payment with a different exponent.

**Research target sharpened:** to transfer CRT-style unprovability to ordinary S₂¹/PV, it suffices to refute every fixed-power obstruction for one and the same fixed V and T rather than construct a single giant model directly. In contrast, verifying each finite k using a *different* verifier V_k (with increasing security/witness exponent) does not establish (2) and cannot be compactness-amalgamated without a uniform common verifier/cap and actual parameter interpretation. No such single-verifier proof currently available. CRT's original LogLog nonproof alone does not contradict the fixed-power conclusion, and the §1 actual models show why model structural closure cannot refute it automatically. Z2731's exhaustive-forgery and all-false-proof-padding barriers still apply to attempting a common-verifier security strengthening.

## 4. Verification and next work

`ExactLogLog2739.lean` checks literal Nat.size double-marker exactness/surjectivity, monotonicity and FP output bounds, initial-cut monotonicity, fixed multiples and polynomial output closure, exact LogLog inverse, finite power gap, finite-payment monotonicity, shrinking/union of good windows, paid exponential receipt length, linear-to-square and adjacent-bad cube inequalities. These are finite natural-number arithmetic/logical kernels, not formal serialization of nonstandard model construction or compactness. The ordinary mathematical cut and compactness proof is written above with exact assumptions.

The new model/compactness criterion concerns fixed-verifier ordinary positive models, not literal EF proof certificates themselves. No new original 5.14/5.15 nonproof, no EF simulation from CRT, no unrestricted ordinary NP=coNP independence from generic OWF. The next direct work should attack the **single fixed-k obstruction uniformly in V from an actual hypothetical proof**, or credible short-EF source restriction; merely repeating the core criterion or changing verifier family is not progress. No public push.

Final replay: 15 principal Lean checks, 2 axiom-free, no sorryAx. Finite controls provide literal marker construction, virtual output-length bounds (no gigantic string materialization), good/bad-window and finite-cut inequalities. These finite checks are not evidence of CRT consistency or a nonstandard model. Run replay.sh from within the repo.
