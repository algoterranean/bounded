# ROOT2543 — Exact EF proof-gap criterion for true-arithmetic initial-cut countermodels

## 1. Actual 5.15 statement and rate functions

Fix the particular conventional EF proof predicate and formula coding used in Oliveira, [Meta-Mathematics of Computational Complexity Theory](https://arxiv.org/abs/2504.04416), §5.2.2 Eq. (12). The target is

  Ψ_EF = ∀ x ∃ φ≥x [Taut(φ) ∧ ∀π (|π|≤Q(|φ|) → ¬Proof_EF(φ,π))],

where Q(n)=n#n=2^(|n|²). Keep this exact threshold and proof encoding. No substitution of a merely p-equivalent proof system.

For standard natural n define:
- J(n): maximum over valid tautologies of **exact length n** of their shortest EF proof lengths, zero if none;
- F(n)=max_{l≤n}J(l), the cumulative shortest-proof length profile, a monotone total function;
- H(n)=max(F(n), n²+2), a monotone growth/closure operator.
These functions are effective by exhaustive finite search and completeness of ordinary EF. Their graphs and all fixed finite iterates are definable in ordinary arithmetic; full true arithmetic has the actual totality/maximizer properties. No feasible algorithm or PV-definability of F/H is assumed. Compare Krajíček's classical proof-size growth function s_P(n) in https://www1.karlin.mff.cuni.cz/~krajicek/frege.pdf; the new use here is the exact initial-cut window criterion and 5.15 threshold, not a novelty claim about the rate function itself.

For standard k≥0, define the interval condition E_k(m):

    ∀ n ∈ [m, H^k(m)], J(n) ≤ Q(n).

**Theorem (initial-cut characterization).** The following are equivalent:
1. For every fixed standard k, infinitely many standard m satisfy E_k(m).
2. There is a nonstandard model of full true arithmetic (with actual LPV functions) and a nonstandard initial submodel, closed under all fixed polynomial-time functions, which falsifies the actual sentence Ψ_EF.

Moreover, that initial submodel satisfies the full Buss T₂ hierarchy and all true universal-open PV axioms U_FP. Consequently (1) plus standard truth of Ψ_EF implies independence of Ψ_EF from T₂+U_FP, and therefore from bare S₂¹ (Oliveira 5.15). Condition (1) is not proved, is not a known widely accepted complexity assumption, and is *not* implied here by EF not p-bounded, NP≠coNP, or P≠NP. This is an exact characterization of one particular true-arithmetic initial-cut route, not an if-and-only-if for arbitrary models/theory independence.

## 2. Sufficiency, no fixed polynomial or quasipolynomial cap required

The standard sets E_k are nested because H increases. Under (1), select a nonprincipal ultrafilter containing each set E_k and all cofinite sets. In the elementary ultrapower, take the nonstandard number m represented by identity; all E_k(m) hold for standard k. Equivalently use compactness with the full true standard arithmetic theory and the fixed-k conditions plus arbitrarily large m. F, J, H are evaluated by their actual definable functions in this ambient model A.

Use the generated **length** cut C={n∈A: n≤H^k(m) for some standard k}. Set I={x∈A: |x|∈C}. These are external cuts. Since H(n)≥n²+2, every fixed polynomial of n∈C is again in C: if n≤H^k(m), a fixed finite number of further squarings exceeds any fixed power and constant factors. Thus I is initial and closed under all LPV functions (each fixed FP output has polynomial length bound in input lengths). The same holds for smash, ordinary arithmetic and canonical word operations. Bounded formula truth is absolute to A: each term evaluated on parameters in I stays in I, and every bounded quantifier ranges over exactly the same values. For any bounded induction instance and endpoint in I, all earlier indices are in I, so full PA induction in A gives the corresponding assertion in I. Hence I satisfies T₂, and universal-open truth is inherited (U_FP). It need not satisfy PA or be an elementary submodel of A.

F closure: if n≤H^k(m), monotonicity gives F(n)≤F(H^k(m))≤H^(k+1)(m). Thus for any ambient tautology of length n in C, its shortest proof length belongs to C. Formula truth is absolute since actual quantifier over assignments is bounded, and the proof checking is actual LPV open. So I is EF-complete.

Choose anchor a=2^(m−1) of actual length m, represented in I by the definition of I (ambient PA supplies it). If φ≥a is tautology in I, its length n≥m and n∈C; choose standard k with n≤H^k(m). E_k(m) in A ensures J(n)≤Q(n). A shortest EF proof has length≤J(n)≤Q(n) and length≤F(n)∈C, therefore its code belongs to I. Literal proof check and the numerical Q(n) comparison agree in I. Hence no such φ can witness Ψ_EF at anchor a. I satisfies its negation.

Distinct from Z2539's fixed subquasipolynomial cone: C may contain proof lengths MUCH LARGER than Q(m) as a global bound, but proof bounds needed for Ψ are local Q(|φ|). E_k tracks those actual local bounds in every growing window. We do not need all proof lengths below the anchor's Q(m).

## 3. Necessity, including exact max/min closure

Let I be any nonstandard initial LPV-closed submodel of a model A of full true arithmetic, with ¬Ψ_EF at anchor a∈I. Let C be its length cut. Choose a nonstandard m∈C with m>|a| (nonstandard I has a nonstandard length, and C has no largest element under fixed polynomial closure). Every tautology φ∈I with length≥m has φ≥a, and hence an actual EF proof in I of length≤Q(|φ|).

First I is EF-complete for smaller tautologies too. Given any tautology f∈I, pad by harmless explicit tautological conjunctions/implications to a valid formula f' with length≥m, using a represented unary marker of length m. This is an ordinary fixed polynomial-time syntactic operation in explicit inputs; its formula length remains in C. Tautology truth is preserved. The usual ordinary EF proof projection from f' to f has polynomial paid length/time (append the fixed elementary implication after extracting/identifying the conjunct; in a fixed ordinary EF syntax), hence the proof of f' in I supplies one of f in I. These are standard fixed syntactic operations in the chosen EF system, not an assumption of feasible disjunction or general proof search. They hold in A and the fixed FP operations preserve I. Same argument can use any standard feasible tautology-preserving padding with feasible proof projection. This proves the actual EF-completeness needed here; merely having one proof per externally enumerated formula would not suffice.

Now for any n∈C, in A pick a tautology f of size≤n attaining F(n) (if none then F(n)=0). f∈I by length and initiality; its tautology truth absolute. EF completeness supplies proof π∈I. As F(n) is the maximum of minima and f attains it, F(n)≤|π|, whence F(n)∈C. This uses no recursive saturation or externally uniform cap: one actual maximizing f in A suffices. Polynomial closure gives n²+2∈C, so all H^k(m)∈C.

For every n∈[m,H^k(m)], by initiality n∈C. Every ambient tautology of such length belongs to I and is taut there. Under ¬Ψ at a, each has proof in I of length≤Q(n); the proof check and bound hold in A. Thus E_k(m) holds in A for that nonstandard m. Since A is elementarily equivalent to the standard structure (with the definable rates), E_k must hold for infinitely many standard m; if bounded by a standard N, that universal bound would also hold in A. This proves necessity.

## 4. Equivalent next-hard-length gap form and explicit barriers

If Ψ_EF is standardly true, define b(m)=least n≥m with J(n)>Q(n). Total but not necessarily feasible. The exact condition (1) is simply

    ∀ fixed k, infinitely many m : b(m)>H^k(m).

If b(m)≤H^k(m) eventually for some fixed k, this route is impossible. In particular a fixed polynomial-syndetic occurrence of hard lengths (for some d, ∀large m ∃n∈[m,m^d] with J(n)>Q(n)) suffices to block it, since H iterates dominate every fixed polynomial. An explicit uniform FP family eventually whose actual proofs exceed Q(its own formula length), with length ≥m and ≤poly(m), supplies such hard lengths. Merely an explicit eventually superpoly family below quasi threshold does not. This mirrors the robust-length-window distinction in the conventional PA research, but does not claim a link to ordinary P vs NP.

Z2539's favorable subquasipoly-cone windows imply (1) through the countermodel construction, but the converse need not hold at the abstract **rate profile** level. Construct synthetic J(n)=Q(n) at ordinary n and 2Q(n) at rare spikes n_s=2^(b_s). Choose b_(s+1) larger than s successive iterations of h↦(h+1)² starting at b_s+1. At m=2^(b_s+1), earlier spikes are below Q(m), so H(m)=Q(m). The first s iterates remain below next spike; E_s(m) holds, and all k recur. However J(n)≥Q(n) for every n. No H-closed cut containing an anchor m can have all its lengths below Q(m) because F(m)≥Q(m) and the next H iteration overshoots. Thus the general rate-gap criterion permits certain profiles whose *every* EF-complete initial-cut candidate must escape the old global quasi ceiling. This is only a logical calibration of synthetic integer rate profiles, NOT an example of actual EF proof complexity and not a demonstration of strict implication between actual EF conjectures.

## 5. Verification and scope

GapCut.lean verifies seven axiom-free kernels: initiality, F closure of length cone, good local intervals, initial-cut necessity, maximizing formula closure from completeness, and fixed-anchor ceiling obstruction (definitions of iter/cone included). profiles.py verifies 84 synthetic power-gap controls without fabricating EF lengths, 216 length power-cap controls, and 500 finite truncated exact-length profile controls. Nonstandard ambient model construction, padding and actual EF semantics above are external mathematical arguments, not an end-to-end Lean model-theoretic proof. Prior art consulted on ordinary proof-size function and bounded arithmetic/propositional connections (Buss https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/index.html, Krajíček frege.pdf, Oliveira). No comprehensive novelty claim, no proof of standard E_k for genuine EF, no unconditional solution. Next challenge either derive credible proof-rate gap premise (it is strong), or construct a non-initial/true-U-dropping S₂¹ model using Z local repairs. User's main conventional PA D objective remains separate.

### 6. Bare-PA weak-consistency windows (no assertion that the standard rate gaps hold)

The same proof has a useful proof-sensitive version. For a fixed ordinary EF syntax, exhaustive truth-table testing and the elementary truth-table proof construction give an explicit primitive-recursive upper bound for proof search on every tautology of length n. Consequently J(n), F(n), and each fixed H-iterate and E_k(m) have primitive-recursive graphs (truth tables, bounded proof-code enumeration, finite min/max), whose defining totality/maximizer properties and harmless tautology-padding/proof projection can be proved in ordinary PA by arithmetizing the finite algorithms and induction. In this external argument we use these standard conventional PA arithmetization facts, not a claim they have already been verified against the project's literal native EF checker in Lean.

Replace (1) by the strictly proof-sensitive requirement

    for every fixed standard k,N, PA + ∃ m>N E_k(m) is consistent.

Because the window predicates are nested and lower-bound constraints reduce to their maximum, every finite fragment of PA plus one constant m with all E_k(m) and m>N for every standard N is consistent. First-order compactness yields a genuine arbitrary PA model A with such a nonstandard m. Apply exactly §2 inside that model (using PA-provable ordinary EF proof checking/completeness/maximizer/padding facts, not true universal extra axioms). Its H-generated length cut satisfies T₂ and ¬Ψ_EF, hence bare S₂¹ nonproof. It need not retain U_FP. Conversely if any nonstandard LPV-closed initial cut of a PA model refutes Ψ_EF, §3 gives E_k(m) for a nonstandard m in its ambient PA model, witnessing each of these relative consistency assertions. This is therefore an exact bare-PA-ambient initial-cut criterion subject to the stated ordinary arithmetization, not an unconditional construction. If Ψ_EF is standardly true, the weak-consistency criterion yields conditional independence in full bare T₂ and S₂¹, even when the analogous true-arithmetic windows do not recur standardly.

For PA+all true Π₁ sentences the weak consistency of the fixed-N,k existential assertion collapses to its standard truth, because E_k is primitive recursive: if there is no standard m>N with E_k, its universally quantified negation is a true Π₁ assertion (using the PR defining graph). Thus the stronger ambient theory requires the actual standard windows of (1), whereas bare PA may admit a nonstandard witness to a false finite-iteration existential. This sharpens the earlier ROOT2535 distinction without inventing a guarded sentence: the target Ψ_EF itself is unchanged. The unproved weak-consistency family is the next exact proof-sensitive question, not a plausible theorem merely because it is syntactically simpler. The abstract finite_window_merge Lean lemma checks the largest-index reduction used in compactness. Final eight axiom-free checks.
