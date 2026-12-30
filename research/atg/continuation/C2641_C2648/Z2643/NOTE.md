# Z2643 — Bare S₂¹ proof extraction to near-polynomial NP-oracle generators of ordinary EF-hard tautologies

This cycle avoids assuming a Q-paying or even true-universal model of the negation. Instead it establishes a new **necessary standard computational consequence of a hypothetical bare S₂¹ proof of Oliveira's original Ψ_EF**. It is proof-sensitive and quantitatively different from the canonical selector-model NG_QP criterion. It does not prove unprovability without an additional hypothesis and does not claim that hypothesis is accepted.

Primary problem reference: [Oliveira, Meta-Mathematics of Computational Complexity Theory, Thm 5.13 and Open Problem 5.15](https://arxiv.org/html/2504.04416v1#S5.SS2.SSS2). Use its exact formula

    Ψ_EF = ∀ a ∃ φ≥a [ Taut(φ) ∧
       ∀ p (|p|≤|φ|#|φ| → ¬Proof_EF(φ,p)) ],

with Taut(φ)=∀y≤φ Sat(φ,y). Formula/proof syntax and physical bitlength are the fixed original ordinary EF representation. Q(L)=L#L=2^{|L|²} for numerical formula length L. Invalid formula codes are handled according to the chosen literal original validity/Sat convention; the witness is a valid ordinary formula as in the question. We do not substitute a p-equivalent checker that could change Q-size hardness. Full semantic LPV graph symbols are used for ordinary computation; actual formed syntax kernel below is an explicit verifier-code interface, not newly assuming a universal EF soundness compiler.

## 1. An auxiliary universally axiomatized expansion whose reduct satisfies bare S₂¹

Consider the **standard** expansion of LPV by symbols for every fixed ordinary FP^NP function (polynomial time with SAT oracle). Let U₀ be its full set of true universal-open sentences in this expanded language. This is an auxiliary proof-theoretic device, not an axiom added to the intended target theorem. Every model of U₀ has an LPV reduct satisfying bare S₂¹:

- Standard universal base/defining arithmetic axioms are included.
- For a fixed strict Σ1b formula ∃w≤b(ρ) R(w,ρ) with actual open FP checker, introduce standard NP truth bit D_A(ρ) and least bounded witness function W_A(ρ) (dummy if none). The latter is FP^NP by binary search using SAT; there is no claimed FP witness. The true universal-open implications D_A=1→[W_A≤b and R(W_A,ρ)] and [w≤b∧R(w,ρ)]→D_A=1 for all w, with Boolean D_A range law, hold in every U₀ model. Thus its internal truth of A is *exactly* D_A=1.
- More general usual Buss Σ1b syntax is handled by induction on finite syntax with actual truth bits for each subformula and bounded existential witness/universal counterexample selectors. Standard truth for a fixed Σ1b/Π1b formula is in P^NP; searching a bounded witness for its Σ1 existential step, or counterexample for Π1 universal step, uses polynomially many such oracle queries on prefix-restricted formulas. Sharply bounded quantifiers are enumerated in polynomial time, with the actual matrix truth bit; choosing a witness/counterexample for these is also FP^NP. Atomic/connective truth relations, witness existence/counterexample equivalence implications are actual true universal-open sentences. This avoids presuming a model's sharply bounded domain is full or using an unproved normal-form equivalence circularly. Strict LPV normal form alone already captures the central construction.
- Fix an actual Σ1b PIND instance A(x,ρ). Define a standard function B_A(t,ρ) that, if D_A(0,ρ)=1 and D_A(t,ρ)=0, finds an actual adjacent parent-child pair along the binary halving chain from t (otherwise dummy). There are ≤|t| prefixes to check; each uses D_A, so this is FP^NP. Its true universal-open boundary law is

      D_A(0,ρ)=1 ∧ D_A(t,ρ)=0
      ⇒ D_A(half B_A(t,ρ),ρ)=1 ∧ D_A(B_A(t,ρ),ρ)=0.

  Hence a hypothetical PIND failure in any U₀ reduct produces its actual contradictory step, so PIND holds. If the chosen presentation also lists ordinary sharply bounded induction separately, use the analogous standard least counterexample selector on x≤t for the sharply bounded predicate (NP query plus binary search; sharper truth test FP), with its true universal-open adjacent law. No unbounded induction is added.

Thus if bare S₂¹ proves Ψ_EF, by ordinary first-order completeness U₀ proves Ψ_EF, because *every* model reduct satisfies that theory. U₀ is universal in the expanded signature; despite being all standard-true matrices, it is not full true arithmetic. No effectiveness of axiomatization of U₀ is needed, because a proof uses only finitely many of its sentences. This conditional consequence starts from a **bare S₂ proof**, not from existence or impossibility of a U_FP+Tail model.

## 2. Finite Herbrand teacher-student extraction with exact original cap

Let θ(a,φ,y,p) be the actual open matrix of Ψ: φ≥a, y≤φ→Sat(φ,y), and |p|≤Q(|φ|)→¬Proof_EF(φ,p) (include ordinary validity where explicit). GameMatrix2643.lean constructs this literal matrix in archived BinaryPVOpenInduction with actual formed Sat/proof-code interfaces and checks standard semantics. Short proof cap uses actual sh(len φ,len φ) exactly.

Assume bare S₂ proves Ψ. By §1 U₀⊢Ψ. Negate at new constant a and Skolemize the existential counterexamples using two new unconstrained function symbols g₁,g₂:

    U₀ + ∀φ ¬θ(a,φ,g₁(φ),g₂(φ))

is inconsistent. Equality is handled by the ordinary equality version of Herbrand's theorem. Since theory is universal, Herbrand gives a **finite ground-instance inconsistency** with terms built from a, existing FP^NP functions, and the two answer-oracle functions g₁,g₂. Include all finitely many queried subterms of g₁,g₂ occurring in the selected ground instances; evaluate them in dependency order (innermost first). Repeated equal numeric arguments use the same stored pair. Also ensure answers supplied for each final explicit ground instance of the added Skolem formula. Number of queries r is fixed by the hypothetical proof, independent of a or teacher response lengths. Evaluating a term between queries is a fixed composition of ordinary FP^NP functions, polynomial in physical lengths of a and previous response words (degree fixed by the finite proof). This is a finite adaptive student algorithm, not an assertion that a bounded S₂ proof gives FP output directly.

For **every** total response assignment g₁,g₂ on standard naturals and every standard anchor a, at least one of the selected ground instances of ¬θ must fail: all finitely many U₀ ground instances remain true in standard arithmetic under any interpretations of the new response symbols. Thus no teacher can supply legal defeating replies at all these queries. Legal reply to candidate φ means:
- if φ<a (or invalid as per literal syntax), dummy replies defeat its eligibility/matrix;
- if φ valid eligible but not taut, an actual falsifier y with y≤φ;
- if φ valid eligible and taut, an actual ordinary EF proof p with physical length≤Q(|φ|).

The finite query list may include other intermediate φ terms not originally final matrix instances; requiring legal replies to these too only helps our stopping algorithm, because a failed reply can itself be returned as a hard formula. If all required queries have legal replies, cache them by exact numeric φ and totalize the unused inputs of g₁,g₂ arbitrarily. The selected ground instances all hold in standard arithmetic, contradiction. This proves the finite-round adversarial extraction precisely, including consistency on repeated queries. No compactness existence of a nonstandard Tail model is used in this necessity argument.

## 3. Quantitative capped teacher simulation: genuine hard output in much smaller oracle time

On ordinary unary input 1^n for n≥2, choose explicit numeric anchor a=2^{n−1} (bitlength n). Then φ≥a implies physical bitlength |φ|≥n; this is why the output-size lower bound is retained from the original numeric order. Let integer c≥1 with c≤|n| (numeric bitlength of n); it may vary with n. Simulate the fixed proof-dependent student with the following actual polynomial-cap teacher:

1. If candidate ineligible, reply dummy according to the literal matrix.
2. Decide whether candidate is a tautology using SAT oracle. If not, obtain an actual satisfying assignment of its negation by standard bitwise NP witness extraction, physically bounded by formula size, return actual falsifier.
3. If eligible tautology, decide if the original ordinary EF verifier accepts any proof of length≤|φ|^c. Pay the full explicit domain length in this external algorithm; Cook-checker reduction to SAT is polynomial in it. If such proof exists, extract its actual bits using NP oracle and give it back. If none exists, halt and return φ.

Step 3's cap gives legal replies in §2: physical formula length L=|φ|≥n has numerical bitlength |L|≥|n|≥c, so

    L^c ≤ (2^{|L|})^c ≤ 2^{|L|²} = Q(L),

the exact original cap. GameMatrix checks this integer inequality and exact falsifier/proof response semantics. No proof-system translation can enlarge Q silently. Any failure to find proof is a genuine negative SAT-oracle answer about an explicit bounded verifier relation, not timeout or an ordinary unsuccessful proof search.

If all queries receive legal replies, totalize the unused teacher map and contradict §2. Thus this deterministic algorithm halts with an actual tautology of length≥n and shortest ordinary EF proof length **strictly greater** than |φ|^c, for every n large enough (indeed all compatible n,c, with harmless finite coding exceptions). Same fixed student serves for every choice of cap exponent c: the simulation is a uniform parameterized ordinary oracle algorithm. It is not necessary to first know which query will be hard.

Let T_j denote total physical input/reply size up to round j. Since the student consists of finitely many fixed polynomial-time SAT-oracle computations, its time and formula lengths before next reply are at most (T_j+2)^d for a fixed exterior d. The padded teacher proof query, SAT reduction and bit-by-bit proof extraction all run in time (T_j+2)^{D(c+1)} for a fixed D independent of n,c, and reply length at most that. Thus log(T_{j+1}+2) ≤D'(c+1) log(T_j+2), possibly enlarging D' for all finite rounds. Over r fixed rounds the total log time is O((c+1)^r log(n+2)), so time

    n^{O((c+1)^r)}.

For fixed c this is ordinary FP^NP, **for every fixed c, one eventual c-hard formula generator**. The same proof-dependent r and uniform algorithm provide a quantitative relation between c and generator complexity. FiniteGame2643.lean checks the abstract finite-run totalization/failed-teacher implication and the exact fixed-round resource-growth kernel. Herbrand extraction and oracle runtime analysis are external mathematical arguments.

### Near-polynomial superpolynomial-hard generation

For any prescribed η>0 choose fixed positive rational δ<min(1,η/r) (take r≥1, otherwise the direct witness is simpler). Use c(n)=max(1,floor(|n|^δ)) computed as an integer exponent/rational root in polynomial preprocessing. Then c(n)≤|n| for large n, and c(n)→∞. The extracted deterministic SAT-oracle generator has time

    2^{O((log(n+2))^{1+η})}

and outputs at EVERY sufficiently large n an ordinary tautology φ_n with physical length ≥n and shortest genuine ordinary EF proof > |φ_n|^{floor(|n|^δ)}. This is a genuine eventually superpolynomial-hard generated family, with quantitative superpolynomial rate. Since output length is at most total time, it also gives proof length 2^{Ω((log|φ_n|)^{1+δ/(1+δr)})} (up to harmless constants). It does not necessarily reach the original Q cap for the output; the theorem is a necessary weaker hardness consequence of hypothetical **proof** of original Ψ, not equivalence of lower-bound sentences.

## 4. Two exact non-generability sufficient criteria for bare S₂ unprovability

Contrapositives of §3 (without assuming existence of a true-arithmetic or Q-paying Tail model):

- If for some fixed integer c≥1 there is NO ordinary deterministic FP^NP algorithm on 1^n that eventually always outputs a valid tautology of length≥n requiring ordinary EF proofs longer than |φ|^c, then S₂¹ does not prove the original Ψ_EF.
- If for some η>0, for every δ>0 there is NO ordinary deterministic SAT-oracle algorithm running in time 2^{O(log^{1+η} n)} whose output at every sufficiently large n is an eligible ordinary tautology requiring proof length >|φ|^{floor(|n|^δ)}, then S₂¹ does not prove the original Ψ_EF.

If original Ψ is also true in standard arithmetic, either premise implies its two-sided independence from bare S₂¹ (standard model excludes proof of ¬Ψ, unprovability above excludes proof of Ψ). These are standard computational proof-sensitive necessary consequences, not restatements of consistency/model existence, and do not depend on the full Q-paying selector-model hypothesis NG_QP. They are not claimed logically weaker than NG_QP because they trade slower resources for lower required proof hardness. They may be more compatible with **nonuniform dense exponential EF lower bounds** than NG_QP: the Z2619 exhaustive search of all small source formulas in order to exceed a mildly superpolynomial output cap requires greater resources if source exponential exponent is small. For instance, source length ≤log^{1+η} n and proof hardness scale 2^{m^ε} with (1+η)ε≤1 does not, by that source padding argument, even exceed every fixed polynomial in n. This is an analysis of that explicit exhaustive route, not a separation proving the hypotheses compatible. A uniformly FP-generated genuinely exponential-hard family on every long unary input would contradict these premises as well.

No accepted complexity conjecture is currently known to supply either criterion; avoid describing them as minimal consensus assumptions. The literature on ordinary hard tautology generators from [Krajíček 2012](https://arxiv.org/abs/1212.1789) involves a generated set not p-bounded (infinitely-often superpolynomial hardness suffices), not necessarily an eventual-every-input guarantee or this quantitative NP-oracle runtime. Nonautomatability is proof finding on a given formula, not producing a hard formula; PH noncollapse alone does not imply these specific generation lower bounds. Unlike an attempt to maintain arbitrary high true-universal closure on a non-Q model, the extraction establishes an unconditional **if-bare-S₂-proves-Ψ then these specific slow generators exist** theorem by finite proof reasoning. It does not assert the generators actually exist.

## 5. Verification and scope

GameMatrix2643.lean instantiates the actual archived OpenFormula grammar for θ, verifies standard literal matrix interpretation, eligibility/falsifier/proof teacher responses, and exact standard polynomial-cap ≤ smash inequality. The arity-two verifier code interface is explicit; we do not claim that replacing arbitrary original ordinary EF formulas by native raw CNF encoding preserves exact cap. FiniteGame2643.lean verifies actual finite response totalization/failed-teacher logical kernel and integer recurrence; witness of its win premise is the external ordinary Herbrand extraction described above, not a Lean axiom of unprovability. Both kernels apply to original θ without arbitrary proof system assumptions.

controls.py checks actual marked historical raw Q.Val and actual historical R2545/D2538 negative-CNF EF checker: authentic stored 7-bit raw/239-bit EF target proof accepted, marker-truncated proof rejected, complete exhaustive scan of tiny cap all 128 proof-code candidates rejects, actual proof legal at a higher polynomial cap within Q, actual empty-CNF falsifier accepted, and 2,058 numeric polynomial-vs-smash inequalities. These are literal native checker-interface examples, not a replacement of the ordinary formula syntax or evidence for unproved hard generators.

No actual proof of original 5.15 yet, no unconditional independence. No GitHub push.

Final verification: 9 explicit principal Lean checks (3 finite game, 6 actual matrix/cap), all ordinary axioms only, none axiom-free, no errors or sorryAx. Exact pinned Lean/archive and restored Mathlib path for the literal formula module. Replay script provided.
