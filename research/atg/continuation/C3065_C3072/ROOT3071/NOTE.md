# ROOT3071 — Adelic modular count certificates from amplified binomial coordinates

A concrete arithmetic-geometric count resource for D2346's actual capped source family, extending A3062's exact real exponential-polynomial zero test to **approximate local-place identities of diverging tensor powers**. Unlike simply choosing a modulus bigger than the entire integer height, the local bound can be logarithmic in the length parameter while the coordinate's integer bitheight is linear or larger. No new conventional D independence yet; no BRCP, PaidEscape or ordinary unary-hull D.

## 1. Effective local precision bound

Fix a prime p and fixed positive natural U,V,A,B with p not dividing UVAB, A ≠ B. Define the nonnegative integer signature

    X(m)=|U A^m−V B^m|,   m≥0.

The same absolute difference can be realized as a rank-one tensor coordinate difference of two fixed diagonal scalar factors, with m copies. When X(m) ≠ 0,

    v_p(X(m)) = v_p((U/V)(A/B)^m−1).

Yu's explicit p-adic logarithmic forms bound supplies an effectively computable constant C=C(p,U,V,A,B)≥1 such that

    v_p(X(m)) ≤ C ceil(log₂(m+3))

for every such m. Source: Kunrui Yu, *p-adic logarithmic forms and group varieties II*, Acta Arithmetica 89(4), 337–378 (1999), [original paper, Theorem 1, (1.9)–(1.10)](https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8944.pdf). Apply n=2 with units α₁=U/V, α₂=A/B and exponents 1,m, B_parameter=max(3,m). If the field condition (1.2) is not satisfied over Q, adjoining the specified ζ₃ or ζ₄ gives an explicit fixed finite number field, with prime over p and known ramification; its ideal order on rational numbers is e times v_p. The explicit constant divided by e and enlarged to an integer suffices. Redundant α₁=1 can be removed; alpha₂≠1 by assumption, zero residual excluded. No undecidable test for a general recurrence or for a zero linear form is required. The equality X(m)=0 holds at most once, since (A/B)^m is strictly monotone in m. A root need not be computed to bound its count; if desired, comparison of exact positive rational powers with V/U and monotonic growth/decay determines the unique possible nonnegative integer root by a terminating search. (The case A=B is handled separately as constant ratio, possibly identity, not by asserting unique root.)

An elementary subfamily requires no transcendence theorem: if A,B are odd and A≡B mod 4 for p=2 (or p odd and A≡B mod p), and the fixed coefficient ratio equals (B/A)^r, then X is proportional by p-units to A^{|m−r|}−B^{|m−r|}. For m≠r, LTE gives v_p(X(m))=v_p(A−B)+v_p(|m−r|), at most c+floor(log_p(m+r+1)); for p=2 the congruence mod4 ensures the simple equality. This is strictly stronger than the archimedean height bound for exponentially growing X.

## 2. Tensor amplification with controlled local error gives the original PCM count

Fix the **actual** historical marked raw Val checker V_raw, uniformly explicitly clocked h_j, unary generator g and real unary-P mask S. Suppose a partial effective certificate producer (defined on every nonempty success row) supplies for row j constants p,U,V,A,B as above, effective m₀ and rational δ>0, and verifies the following on every actual successful standard length m:

    V_raw(g(m),h_j(m))=true and S(m)
      ⇒ p^{Q(m)} | X(m)^{t(m)}+E(m),
         p^{Q(m)−L(m)} | E(m),

with integers t(m)≥1, Q(m)≥L(m)≥0, and for all m≥m₀,

    Q(m)−L(m) ≥ t(m) δ m.

Here the second implication is an **actual proof of error precision**, not just a real/norm-size error claim. Q is required precision, L is a paid loss in valuation, and E can be any signed integer (Lean local kernel uses nonnegative residue representatives). For the natural ATA regime t diverges, L/t can vanish compared to the target per-copy rate, even if L itself grows. E could have arbitrarily large real height; its p-adic valuation relative to Q is what matters. For every successful m, the two divisibilities imply p^{Q−L}|X^t. If X≠0 then Q−L ≤ t v_p(X) ≤ t C ceil(log₂(m+3)). Because δ m eventually dominates C ceil(log₂(m+3)), explicitly choose a computable B₀≥m₀ with the strict reverse inequality for all m>B₀, e.g. use the elementary bound ceil(log₂(m+3))≤4 sqrt(m) for m≥1 and B₀≥ceil((4C/δ)^2)+1. Thus after B₀ every success has X=0. There is at most one such exception, and the number of actual successful distinct m is at most B₀+2 (including m=0). This is an actual partial computable CountModulus under the exact archived definition. No computation of the actual finite success set or last success needed; only the explicit certificate constants/bounds are computed. The source cert's verification may take arbitrarily long as permitted by the archived interface; it cannot assert eventual finiteness without a number.

For a finite product signature Π_i X_i(m)^{t_i(m)} with fixed binomial coordinate factors and paid positive integer powers, if none vanish then valuation is ≤Σ_i t_i(m) C_i ceil(log₂(m+3)). If the retained required precision is ≥δ m Σ_i t_i(m) eventually, the same argument proves success at most B₀+1+number of factors. This is a genuine product/tensor amplification local criterion even with dimensions and powers increasing, provided the number of distinct certified coordinate factors and constants are paid and fixed for each row. If factors vary with m, or the prime grows with m, those constants must be re-bounded; no generic shortcut. If one permits L≥Q, there is no precision information. A small archimedean error is not automatically a high-valuation error, so actual source proof of the second divisibility is essential. This is not an asserted proof of arbitrary Skolem zero decidability or general matrix spectrum control.

## 3. Direct D relevance and limits

D2346 gives genuine original-D nonproof for finite KPT learner W if every actually encountered generator has the positive i.o. retrieval or source-local count branch on an infinite P submask. The certificate in section 2 supplies that branch on the **original actual capped challenge rows**, if their actual raw witness bit-check implies the two certified local-place identities with paid resources. It is a different count mechanism from A3062's exact real-zero requirement: high local precision survives nonzero perturbations and forces eventual exact zero by arithmetic rather than using integer height alone. For fixed p and fixed p-unit coordinates, the effective threshold is computable from literal integers and the checked loss/rate. It is nonrelativizing number theory; the generic source obstruction Z3043 does not supply these certificates. For arbitrary W, arbitrary raw Val rows need not have such a binomial residual, and mere existence of a tensor encoding of SAT does not produce this identity. The critical **actual proof-source** obligation remains to derive sufficient binomial residuals and local precision bounds from genuine finite winning proof sources, or derive a positive i.o. witness for those that do not. The result does not settle D independence under P≠NP or any mainstream assumption. The valuation theorem and LTE are established number theory; the new synthesis is their use as effective count certificates for the original proof-source resource, not a claim of a new p-adic bound or general tensor lower bound.

## 4. Verification

`Precision3071.lean`: two clean principal theorems. The first proves forced zero of a natural tensor-power coordinate when retained divisibility exceeds a certified factorization bound. It invokes prime-power divisibility, exact multiplication of valuation by t, and cancellation of error. The second proves the actual inherited `ATG.PaperII.CountModulus` interface for arbitrary actual-valued rows with supplied finite bound and at most one exceptional zero. The Yu bound and asymptotic estimate above are external mathematical proof, not Lean formalization of p-adic transcendence theory.

`controls.py`: genuine historical raw `Val` of a charged modular ripple-sum relation. On unary m, t=m+1, s=m+2, loss=floor(t/2), Q=t*s+loss, actual two Q-bit words x,y, require x+y≡0 mod 2^Q and y≡0 mod 2^(Q−loss) (ignore carry for the modular equality). All gates have full literal assignments and guards on error bits. The row template supplies x=|5^m−5³|^t mod 2^Q by ordinary fixed FP arithmetic in unary m, y=−x mod 2^Q. Since Q=O(m²), bit lengths and native circuit size are physically paid. Exact success criterion is v₂(X)≥s or X=0. At m=1 a nonzero correction works (retained precision 6, total requested 7), demonstrating the residue theorem differs from exact equality. At m=3 signature is zero. Other tested lengths fail. This illustrates actual native structured Val arithmetic, not a new universal SAT witness producer: the modular circuit accepts many assignments and the template is merely one explicit row. Native mutations rejected; separate small-integer controls validate the general arithmetic relation. See logs/counts. No push.
