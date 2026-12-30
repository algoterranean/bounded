# ROOT2023 — Conditional independence of total unary NP search in S₂¹ and a strict same-ambient resource hull hierarchy

## Main theorem and scope

Assume the standard strong resource-bounded-measure conjecture μ_p(NP)≠0 (global p-measure). For every fixed positive integer q, there is an ordinary total polynomially balanced NP search relation R_q whose instances may be restricted to unary words, such that its actual bounded totality sentence is independent of S₂¹(PV) plus all true universal-open LPV axioms. Every fixed ordinary deterministic algorithm running in time 2^{O(n^q)} succeeds on unary length n only finitely often. The same NP language supplied by ROOT2015 yields all q. These are genuine **conditional bounded-arithmetic independence results for total NP search**, not a proof of independence of the conventional deterministic P=NP sentence D. The witnessing implication is classical; our application uses the earlier quantitative hard-family construction, and no broad novelty claim is made.

Moreover all Θ_q have one common explicit negative U_FP submodel, and there are nested, strictly increasing actual LPV substructures of one true ambient ultrapower which successively acquire hard witnesses. This captures real resource information of explicit search witnesses without a generic easy-witness assumption. The hulls need not satisfy S₂¹, nor be initial cuts. This sharp model hierarchy uses a named nonstandard seed, not a claim that the underlying complete theories are always strictly ordered.

## 1. Actual total search

Use ROOT2015's single NP language L that contains a word at every sufficiently large length and has no infinite subset decidable in time 2^{o(m)} on length m. Fix its ordinary polynomial verifier V and a standard finite threshold n0 past which every positive integer input n has an L-word of length n^{q+1}. For finitely many smaller n use one designated dummy tagged certificate.

For any word x of length n≥n0, R_q(x,w) means that w is an honestly framed pair (v,p), |v|=n^{q+1}, p is a genuine polynomially bounded V accepting path for v, and the framing and witness length bound hold. Ignore the actual bits of x. For n<n0, R_q accepts just the fixed dummy. Thus R_q is an ordinary FP predicate, total on all standard x, with a fixed polynomial word-length bound b_q(n). This is a TFNP relation (on unary x it is a tally total search problem). It is not SAT search on arbitrary formulas.

For each q, a fixed finder h that on unary x=1^n supplies actual R_q witness infinitely often with time ≤2^{C n^q} would decide an infinite subset of L in time 2^{o(m)} as follows. Given v of length m, test whether m=n^{q+1} for integer n≥n0 (exact root); run h(1^n) with its declared clock, check genuine R_q output, and accept iff its first field equals v. Infinite successful n give distinct word lengths. Polynomial overhead, including verification and exact root, preserves 2^{O(m^{q/(q+1)})}=2^{o(m)}. This contradicts choice of L. Therefore no such finder succeeds infinitely often, even though the search problem is total on *every* standard input. No need to know n0 effectively from L; it is one fixed standard integer in the finite verifier description.

Equivalently one may compile R_q into the actual Cook/marked-CNF generator on each unary length, as in ROOT2015. The result uses actual output witness recovery, not decision of the tally language (which is trivial because every input has a witness).

## 2. Exact bounded arithmetic consequence

Fix a standard LPV predicate symbol for the actual polynomial-time R_q checker and a length-bounding term t_q(x) (e.g. a smash-derived sufficiently long binary all-ones value bounding the polynomial-length encoding w). Define the ordinary bounded-totality sentence

    Θ_q := ∀x ∃w ≤ t_q(x) [R_q(x,w)=1].

This is a universally closed Σ₁^b sentence when the FP functions are represented in the PV language; if desired include the explicit witness length guard in the quantifier-free matrix. The standard structure satisfies it. Hence any sound theory considered below cannot prove ¬Θ_q.

Buss witnessing for S₂¹ (with polynomial-time function symbols) yields polynomial-time search for provable bounded-existential total relations of this form. The usual proof also admits extra true universal-open axioms: a proof uses only finitely many, and the witnessing interpretation of an open universal axiom is its actual true matrix with no existential witness obligation. More explicitly, in the bounded witnessing induction the added axiom cases simply instantiate their universal quantifier-free matrices; no additional witnessing operation is introduced. Hence the extracted ordinary FP function is correct in the standard model of those true axioms. Alternatively phrase as the standard relativized witnessing theorem for S₂¹ with additional universal axioms in its FP language. This does NOT assert that all true universally closed bounded formulas are harmless; a true universal closure of bounded existential formula can include Θ_q itself.

If S₂¹(PV)+U_FP proved Θ_q, its FP witness function applied to actual unary 1^n would give an all-input finder, contradicting §1, already for q=1. Therefore

    μ_p(NP)≠0 ⇒ for every fixed q≥1,
    S₂¹(PV)+U_FP ⊬ Θ_q and S₂¹(PV)+U_FP ⊬ ¬Θ_q.

By inclusion the same holds in ordinary S₂¹, PV₁ and U_FP. The first implication uses established witnessing machinery; the second is ordinary standard-model truth. The L obtained by the martingale argument is a nonconstructively selected fixed NP language; this result does not name a particular conventional TFNP problem such as factoring. It is stronger than merely showing a fixed solver's correctness unprovable. It is a conditional independence of the totality sentence itself, not conventional P≠NP.

See S. Buss, *Bounded Arithmetic* (1986), polynomial-time witnessing theorem; Buss's primary lecture notes *Bounded Arithmetic I: Provably Total Functions*, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Caleidoscope/talkslides3.pdf for the precise provably-total-functions/TFNP framework. Also Lutz, *The Quantitative Structure of Exponential Time*, §12, https://jacklutz.com/=PAPERS/qset.pdf for nonzero p-measure; ROOT2015 proves the hard family directly. The conditional bounded-arithmetic application is separate from any general claim of novelty about TFNP separation.

## 3. One true ambient, strict resource-indexed witness hulls

Take a nonprincipal ultrapower M of the actual standard structure expanded by all ordinary deterministic string functions computable in time 2^{O(n^k)} for any fixed k≥1. This is a countable language of actual total functions (include padded clocked versions to ensure totality), and contains all ordinary LPV functions. Let a=[1^n] be one nonstandard unary word. For each fixed k≥1 define H_k as the LPV substructure consisting of all values [f(1^n)] with f an actual deterministic unary function computable within 2^{O(n^k)}; constants are included. Closure under every ordinary fixed FP map follows by evaluating finitely many such f and composing a fixed polynomial in their output lengths and times, which stays 2^{O(n^k)}. Thus H_k genuinely models U_FP by universal-open substructure preservation. It contains a and represented carriers of length 2^{n^k}, but no assertion of closure under exponentiation on *all* represented arguments. H_k⊆H_l whenever k≤l, all with same actual ambient M and same a.

For each q≥k, no element of H_k satisfies R_q(a,w): a representative f(1^n) in that hull is a deterministic 2^{O(n^k)} finder, and §1 says actual success at finitely many standard n. Łoś excludes the atomic Val relation in M and hence H_k. In particular H_1 omits all Θ_q simultaneously, with the same named a. This is an explicit common countermodel for U_FP, not merely separate consistency arguments.

Conversely there is a fixed exponent K(q)>q such that every R_q instance at unary n has a genuine witness via brute-force enumeration in time 2^{O(n^{K(q)})}: its width bound b_q(n)=n^{O(1)} and actual verifier are fixed. Thus H_K(q) contains a genuine witness for R_q(a,w). This exhibits actual strict inclusion H_q⊊H_{K(q)}. The result is for the **same seed** a; we do not assert H_K(q) satisfies the full sentence Θ_q for arbitrary parameters.

Choose q_1=1 and q_{i+1}≥max(q_i+1,K(q_i)). Then the countable chain H_{q_1}⊊H_{q_2}⊊... is strict in one standard expanded ambient ultrapower, with an explicit named-seed formula distinguishing each adjacent pair. Strictness follows from absence/presence of a witness for R_{q_i}. H_∞=∪_k H_k is likewise an LPV substructure; each R_q(a) has a witness there. Individual H_k are closed under FP in all their represented arguments, but not complete exponential-time closures in all such arguments. Distinguishing this LPV substructure inclusion from elementary extension and from strict inclusion of deductive *theories* is essential.

These models reinforce L2022's direction: severe hard positive omissions arise even with enormous explicit carriers. They are compatible with all true universal-open axioms, and provide a concrete mathematical obstruction to assuming that ordinary PV's computational closure will automatically supply actual hard positive witnesses. Nothing here constructs D-positive model under measure largeness, or proves PV cannot prove its negation. Use separate proof-specific retrieval or noninitial model methods for that original target.

## 4. Verification scope

Lean verifies honest frame projection, length-distinct witness separation, q-specific padding power injectivity and the elementary simultaneous omission/strict inclusion arguments at abstract hull membership/Val interfaces. Python checks actual raw positive witness existence/projection on finite diagnostic unary families and exact root decoding and finite resource rosters. The nonzero-measure selection, actual general NP verifier, Buss witnessing and ultrapower asymptotics are paper-level. No push.

Fresh controls: 474 exact lengths, 9 actual raw total diagnostic formulas, 148 forged-witness rejects and 14 finite strict roster tests. Five Lean declarations pass, three axiom-free, two ordinary propext/Quot.sound; no sorryAx. These support components only.
