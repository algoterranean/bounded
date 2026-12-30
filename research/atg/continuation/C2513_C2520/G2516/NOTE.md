# G2516 — one genuine alternating arithmetic formula forces enormous PA indicator windows

## Main result

The polynomial-growth reparameterization of G2508 does **not** make genuinely alternating finite PA indicators easy. A specific, very elementary ordinary arithmetic formula already forces a double-exponential jump between every selected grade, despite the indicator's formal growth requirement being only quadratic. For the tail-closed family consisting of this one alternating formula and its tails, the restricted E3 indicator has an **exact equivalent SAT correctness-prefix condition**, with a prescribed primitive-recursive threshold. No SAT solver meeting this actual prefix, or weak-theory nonrefutability of the indicator, is obtained.

Sixteen Lean theorem declarations (sixteen axiom reports, three axiom-free) verify the numerical forcing and sufficiency, all standard mathematical axioms only, no sorryAx. The ordinary arithmetic definability step relies on established Δ0 exponentiation graph theory and is not a full kernel formalization of IΣ1.

## 1. An actual admissible ordinary prenex formula

Work in ordinary arithmetic with 0, successor, +, ×, ≤. The graph `Exp(x,c,y)` of y=x^c has a Δ0 definition in that language, with its elementary multiplicative recurrence and functionality provable in IΔ0; IΣ1 proves its totality. This is a classical definability fact, not exponentiation as an extra primitive function symbol. See Samuel Buss, *First-Order Proof Theory of Arithmetic*, Handbook of Proof Theory, Chapter II, §1.3.1, p. 98, [author-hosted primary chapter](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf). Buss describes the historical Bennett/Gaifman–Dimitracopoulos result. This avoids any hidden expansion of the indicator language.

Define

    H(c) := 2^(2^c).
    R(c,y) := ∃t≤y (Exp(2,c,t) ∧ Exp(2,t,y)).
    θ(c) := ∃y R(c,y).
    Φ := ∀c ∃y R(c,y).

R is Δ0 (the extra t is bounded by y; indeed t≤2^t=y). Thus θ is depth-one and Φ genuinely depth-two ∀∃ in the G2500/G2508 prenex syntax, with θ one of Φ's successive tails. In IΣ1, after expressing H by its unique graph through R, the ordinary bounded evaluation of these formulas is exactly

    θ bounded at L, c ↔ H(c)≤L;
    Φ bounded successively at L,M ↔ ∀c≤L H(c)≤M ↔ H(L)≤M.

The final equivalence uses monotonicity of H. The crucial recurrence is **H(c+1)=H(c)^2**, so this formula precisely matches the quadratic grade-growth requirement G(x)=(x+2)^2.

## 2. Exact forcing from the first nontrivial finite E2 comparison

Suppose b0,b1,b2 obey b1≥G(b0), b2≥G(b1), and A2 contains θ. Literal depth-one homogeneity says, for every c≤b0,

    H(c)≤b1 iff H(c)≤b2.

**Claim b1≥H(b0)**. Proof by induction on c≤b0. H(0)=2≤b1 by growth. If H(c)≤b1 then H(c+1)=H(c)^2≤b1²≤b2. Homogeneity at c+1 transfers this back to H(c+1)≤b1. Conclude H(b0)≤b1. This proof uses only bounded arithmetic reasoning with the PR H function; IΣ1 validates it via totality/functionality of the graph. There is no appeal to a true-arithmetic ambient model, so it applies to the weak-model E2 route too.

Thus any such E2 with a≥2 has

    b1≥H(a),  b2≥G(H(a)).

This is not merely an upper bound on a search for good grades; it is a **necessary lower bound on every actual valid finite diagram**. It explains why using polynomial growth rather than the original exponential g cannot defeat the full truth collection burden when even this simple existential graph occurs.

For the restricted family {Φ,θ,R} (or just {θ,R}), these bounds are tight at E2: choose b0=a, b1=H(a), b2=G(H(a)). θ is bounded true under either later grade for every c≤b0; Φ has only one possible depth-two list at anchor 0, so no comparison. All other comparisons vacuous. H(a)≥G(a) for a≥2 (Lean checked). Consequently in this restricted family the E2 sentence is exactly equivalent, already in IΣ1, to

    ∃ a≥2, legal e,d≤a, d≥1,
           ∀F≤G(H(a)), C(e,d,F),

where C is the genuine conventional finite correctness predicate as G2500. Necessity from b2 lower bound; sufficiency exhibits actual grade witnesses. For larger syntax families containing θ, only the necessity follows without dealing with their additional formulas.

## 3. Genuine alternating E3 and all fixed finite lengths k≥3

Suppose A_k contains Φ and therefore θ,R, with k≥3 and grades b0,...,bk. The tail comparison from §2 at every anchor t≤k−2 forces

    b_{t+1}≥H(b_t)  for t=0,...,k−2.

The last jump, from b_{k−1} to b_k, has no corresponding two-later-grade tail comparison. But now the genuine alternating formula Φ supplies it. At anchor k−3 (no parameters), compare depth-two tuples (k−2,k−1) and (k−1,k). The first bounded Φ evaluates true because H(b_{k−2})≤b_{k−1}; homogeneity makes second true, hence H(b_{k−1})≤b_k. Therefore **every jump** is at least H. Repeated monotonicity gives b_k≥H^k(a), where H^k denotes k-fold iteration, not ordinary powers.

Conversely for the restricted family {Φ,θ,R}, choose b_i=H^i(a). For a≥2, H(x)≥G(x) for every grade x; grades strictly increase. At every anchor i and later j, any c≤b_i has H(c)≤H(b_i)≤b_j, so every tested θ is true. For every ordered pair of later bounds b_j,b_l, H(b_j)≤b_l, so Φ true. R itself has depth zero, no tuple comparisons. Hence these grades satisfy all requested homogeneity.

**Exact restricted-indicator theorem (for each fixed k≥3):**

    E_k^{G,{Φ,θ,R}}
      iff ∃ a≥k, legal ordinary e,d≤a, d≥1,
             ∀ numerical F≤H^k(a), C(e,d,F).

The finite arithmetic equivalence is provable in IΣ1 given the classical Δ0 exponent graph result; no full PA collection or Ramsey argument is used. The Lean file checks all forcing and H-iterate arithmetic, as well as growth and sufficiency truth inequalities, not the entire syntactic arithmetization. For any actual larger A_k containing Φ, the RHS prefix is necessary, not automatically sufficient. If the exhaustive formula schedule places Φ later, apply this result from that point onwards. This is a substantive constraint on any genuinely exhaustive schedule, not a shallow schedule victory.

## 4. Actual solver implications

The E1 actual historical raw unary-name brute-force decider in G2508 guarantees coverage through length O(a² log² a) with exponent a and sufficiently favorable constants (R1316). But even the E2 lower bound b1≥H(a) entails numerical raw bit length at least 2^a, and the E3 bound b3≥H(H(H(a))) is vastly larger. No bound from actual unary distinct-variable enumeration covers this prefix. For a literal exhaustive algorithm enumerating all assignments on an unsatisfiable formula, this can be made a concrete timeout: choose legal old CNF of v distinct positive unit variables together with ¬x0, length Θ(v²). A naive exhaustive branch with no preliminary contradiction shortcut tries 2^v assignments before rejecting. With v≈2^(a/3), input length Θ(2^(2a/3)) is below 2^a for large a, yet log₂ runtime ≥v≫a log₂(n+2)=O(a²), so it exceeds paid exponent a. This demonstrates failure of that specific exhaustive enumeration strategy; it is not a lower bound on all SAT algorithms (an optimized solver immediately spots the contradiction).

A conditional positive range is possible for this restricted family from a genuinely stronger algorithmic hypothesis: if a single fixed ordinary SAT decider runs in (n+2)^{C(1+log* (n+2))} time for a fixed C, then for every fixed k the exact restricted indicator holds. Indeed n≤1+log₂ H^k(a) implies log* (n+2)≤log* a+2k+O(1); for sufficiently large a this exponent is ≤a and e≤a. This is a uniform actual solver on every input in the prefix, not merely easy formulas or i.o. lengths. Such an algorithm is conjecturally very unlikely under stronger hardness; it is not known from P≠NP, ordinary OWFs or PH noncollapse. The restricted family also does not include all arithmetic syntax, so this hypothesis alone does not give the full G2500 criterion.

If IΣ1 were to refute the exact restricted E_k, then for every a≥k and valid e,d≤a there is some failure F≤H^k(a) (or G(H(a)) for k=2). This follows directly from arithmetic equivalence. That is a concrete PR first-failure bound, narrower than the arbitrary Ramsey bound; it remains conditional on a hypothetical refutation. No weak-theory nonrefutability or new independent arithmetic trigger is obtained.

These results also calibrate the earlier universal diagonal growth theorem. Even one simple fixed formula enforces internally arbitrarily high towers as the number of exterior grades increases, although H^k(a) remains PR as a two-variable function; full diagonal grade threshold grows beyond all PA-total functions by G2492 because syntax family expands. Do not confuse this fixed formula forcing with the stronger universal growth theorem.

## 5. Verification and novelty scope

- GradeForcing2516.lean: 16 named theorem declarations, all 16 axiom prints; H_mono, altEval_iff, final_jump axiom-free; others propext/Quot.sound where needed. No custom axioms/sorryAx.
- Controls test concrete H signatures and recurrence, finite alternating truth equivalence, small threshold cases and symbolic resource scale. No nonstandard-model simulation or SAT complexity separation claimed.
- Established graph definability and PA indicator methods are old. The tailored forcing and exact restricted indicator calibration are new work here, but no publication novelty claim without precise prior comparison.
- Bare PA+D, full trueΠ1 PA+D, and P≠NP independence remain open in this research. No push/commit.
