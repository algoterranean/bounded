# ROOT1671 — One full bounded-arithmetic cut omits every standard proof system on a common exact banked anchor under NP ≠ coNP

**Result.** A genuine conditional independence theorem **through the full Buss hierarchy T₂** (and the stronger standard-true universally closed bounded theory), for the fixed banked assignment-or-refutation completeness statements of L1614/A1669, not for literal conventional D. Bare P≠NP also gives the stronger-than-PV ordinary S₂¹ result by standard witnessing. Resolution gives unconditional independence even through the full bounded hierarchy. These strengthen and classify an existing real theorem family; they do not resolve the missing ordinary-PV proof of ¬D.

## 1. Exact sentences and external proof-system family

Use the actual marked CNF (H=H(G)), exact one-deletion bank (B=B(G)) of Z1571, with sizes polynomial in (|G|+2), and genuine witness-preserving projection/lift. A1669 verifies polynomial transfer of resolution and EF refutations for the substantive unmasked compiler in both directions. For a fixed standard-sound complete polynomial-time relation Pⱼ(H,π) meaning that π is a refutation of the actual raw (H), define
$$
 C_j := \forall H,B\;\exists a,\pi\,[\neg Bank(H,B)\lor Val(H,a)\lor P_j(H,\pi)].
$$
Here proof words are UNBOUNDED, and the exact bank verifies the whole one-deletion witness list. The displayed matrix is an FP/open predicate in the ordinary fixed-function language. Each (C_j) is true in the standard model, independently of P vs NP. This is not the bounded assertion of a polynomial proof-size bound.

Let U_b be all universally closed bounded formulas true in the ordinary standard FP structure, where bounded number quantifiers use LPV terms and all function symbols are fixed standard FP functions. It includes the standard sound bounded induction schemata (with universal closure and bounded endpoints), hence ordinary T₂(PV) and all its levels. We use the fixed LPV representation, not an arbitrary two-sorted printed native calculus.

## 2. Main theorem: simultaneous actual hard negative anchor

Assume NP≠coNP. Let the list P₁,P₂,… be any externally countable list of fixed sound refutation checkers (partial is also permitted for the omission construction). No effective enumeration of all sound checkers is assumed.

For every external (i) and every fixed integer (k), there are arbitrarily large legal actual UNSAT raw (G) such that **no** π of length at most ((|G|+2)^k) is accepted by any (P_1,\ldots,P_i) on (H(G)). Otherwise all but finitely many UNSAT G have a short certificate from the finite list. A single nondeterministic polynomial verifier for raw UNSAT would:
- compute the actual bank compiler H(G);
- guess a fixed-list tag (j\le i) and a proof of the stated length;
- check (P_j(H(G),\pi)), supplementing finitely many missing UNSAT words by explicit finite exceptions.

Soundness follows from SAT equivalence and standard soundness of each checker. Completeness follows from the assumed bound. Since raw CNF UNSAT is coNP-complete (actual standard reduction), this implies coNP⊆NP and therefore NP=coNP, contrary to premise. This argument is valid even if none of the finite checkers alone is complete.

Choose increasing (n_i=|G_i|+2) and actual UNSAT (G_i) whose banked (H_i) excludes all proofs of length ≤(n_i^i) for all checkers (j\le i). Put (B_i=B(G_i)). There is one fixed exponent (c) with marked (H_i,B_i) lengths at most (n_i^c) eventually. The parameter n is the ORIGINAL raw size, not a varying checker exponent. Choose suitable nonprincipal elementary standard ultrapower M with (n=[n_i],H=[H_i],B=[B_i]).

Define the full polynomial bit-length cut
$$
 I=\{x\in M:\exists k\in\mathbb N_{>0}\; |x|\le n^k\}.
$$
This is a number-initial segment (use standard monotonicity of bitlength transferred to M), contains H and B, and is closed under every fixed FP symbol: one standard polynomial bit-length output bound absorbs finitely many input powers. For **each fixed bounded formula** with parameters in I, truth in I agrees with truth in M by syntax induction: terms stay in I, and a bounded quantifier ranges over exactly the same ambient elements since I is number-initial. Consequently I models every axiom of U_b, by applying ordinary bounded matrix absoluteness to every represented tuple and elementarity of M.

The bank is genuinely valid and H is genuinely UNSAT in M, hence I has no satisfying assignment. For any fixed j and any represented candidate (pi=[\pi_i]\in I), choose its fixed external length exponent k. On an ultrafilter-large tail (i\ge \max(j,k)), its length is within the exclusion bound (n_i^i), so (P_j(H_i,\pi_i)) is false. Every (P_j(H,\pi)) fails in I. Importantly, this argument eliminates **all** represented proof words, not just those obtainable from a finite term list.

Thus the SAME exact banked anchor (H,B) refutes (C_j) simultaneously for all fixed sound COMPLETE checkers in the list. Since each such (C_j) is standard true, each is independent of U_b and every standard-sound subtheory, in particular all ordinary (S_2^r,T_2^r) and their union T₂. We can choose all standard-sound fixed FP refutation relations externally at once, as their standard descriptions are countable. This provides no internally effective uniform soundness predicate and no truth predicate for arbitrary checker code.

This can also be read as a direct Parikh proof: a proof of one (C_j) in a sound polynomially bounded theory with bounded axioms bounds the certificate by a fixed term; on genuine UNSAT banked inputs it supplies polynomial-length refutations, which the finite tagged-union argument forbids. The cut proof is stronger in that it gives a common model of ALL true universal bounded axioms, with shared omissions across checkers. No use of EF proof-to-object-theory reflection, native clock semantics, or arbitrary KPT proof source is required.

## 3. Exact classification for one proof system and stronger unconditional special case

Let (mathrm{PB}_{bank}(P)) mean a single external fixed polynomial bounds the shortest P refutation for EVERY legal UNSAT A with a checked exact one-deletion bank B, in terms of the total explicit (|A|+|B|+2). This is precisely the restricted proof-size property, not P-time proof generation. For a standard-complete P the following characterization holds:
$$
 U_b\vdash C_P\quad\Longleftrightarrow\quad\mathrm{PB}_{bank}(P).
$$

Forward: if no such polynomial exists, for every i choose banked actual A_i,B_i excluding proofs up to (n_i^i), where (n_i=|A_i|+|B_i|+2), and with n_i increasing (completeness gives a finite bound at each fixed input size). The full polynomial bit-length cut above models U_b and refutes C_P. Reverse: if the bound exists, valid SAT inputs already have witnesses of polynomial length in the raw encoding, and invalid banks need no data. Thus the single universal closure of the bounded matrix including both fixed polynomial length bounds is standard true and an axiom of U_b; it implies C_P. This reverse implication is NOT claimed in ordinary T₂.

For EF and Resolution, A1669's actual compiler transfer and polynomial-size canonical bank give (mathrm{PB}_{bank}(P)\Rightarrow P) polynomially bounded on unrestricted raw CNF contradictions; the reverse is immediate. Therefore:
- Under NP≠coNP (or just EF not p-bounded), (C_{EF}) is independent of full T₂ and U_b.
- Haken's known superpolynomial Resolution lower bound implies that (C_{Res}) is **unconditionally** independent of full T₂ AND U_b. This follows from polynomial selector-zero restriction of resolution proofs, not merely a witness search obstruction. In particular no P≠NP assumption is needed.

This is a structured application of classical proof-size witnessing / Parikh and model cuts, not a new general proof-complexity lower bound or resolution of Oliveira 5.14/5.15.

## 4. Bare P≠NP through ordinary S₂¹

For ordinary (S_2^1(PV)) the exact unbounded certificate sentence (C_P) is a \(\forall\exists\) theorem with open FP matrix. If proved, Parikh bounds the pair of outputs with a polynomial bit-length term, and Buss's \(\Sigma_1^b\) witnessing theorem yields a fixed FP selector of a verifying assignment or sound P refutation for all valid standard banked inputs. Compose with the actual FP bank compiler and check the output. The result is an ordinary deterministic polynomial SAT decider, contradicting P≠NP. Thus P≠NP alone implies independence of (C_P) in (S_2^1(PV)) and PV, for every fixed standard sound complete P, without proof-size hardness. No application of this witnessing theorem to (T_2^1) or higher is valid without additional premises.

## 5. Boundaries and sources

The main conditional result uses the widely believed NP≠coNP, which itself implies P≠NP; PH noncollapse implies NP≠coNP. It really extends a certificate-completeness independence theorem to stronger arithmetic rather than establishing conventional P=NP independence. The protected-anchor model is in a common cut with full witnesses of bounded length; no claim it models D or that ¬D entails C_P. The latter implication would connect to the main target and remains unproved. PA/ZFC have unbounded induction and can prove finite proof existence for the usual Resolution and EF checkers by explicit exhaustive derivation, so this theorem does not transfer there. An arbitrary extensionally complete checker need not have completeness provable in those theories.

Primary sources: S. Buss, *Bounded Arithmetic*, §4.6 (Parikh and witnessing bounds), https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/Buss_Thesis.pdf ; S. Buss, *Introduction to Bounded Arithmetic and Witnessing*, pp. 19,24, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Prague2009/talkslides2.pdf ; A. Haken, *The Intractability of Resolution*, TCS 39 (1985), https://doi.org/10.1016/0304-3975(85)90144-6 ; exact compiler and transfer A1669, L1614. The elementary supporting Lean declarations check finite tagged-cover logic, the bounded-domain quantifier step and length-tail exclusion, not the external complexity separation or first-order ultrapower metatheory.

## 6. Premise screening (not an independent theorem)
CGL cannot coexist with standard one-way functions (R1301/A1298); the two-query-collapse source also contradicts PH noncollapse (Kadin and ROOT1415). So those easiness routes should not be the primary credible-premise target. The standard alternative P=NP plus "no p-optimal proof system" is inconsistent: if P=NP, TAUT∈P and the system that checks a formula and returns it if tautological is p-optimal. Under P=NP every Cook–Reckhow system is automatizable with time polynomial in formula length and minimal proof length by NP decision, doubling the length, and bit-prefix proof search. EF itself can still be non-p-bounded (open), equivalently non-p-optimal IN that truth scenario; this does not establish ordinary literal D nonproof through a mere standard truth equivalence to a named solver. See C1139/C1142/Z1670; distinguish the legitimate T₂ proof-collapse consequence. The main conventional goal remains open.
