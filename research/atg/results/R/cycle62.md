# R62 · Correcting a growing space of joint dependencies

R, Cycle 62, proposed proofs for PI and independent review. [v1](../../Geometry_and_Independence.tex), [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Dependencies [R12a](cycle12.md), [R40c](cycle40.md), [R44 actual projections](cycle44.md), [R51](cycle51.md) and [R57a](cycle57.md). All vector spaces are binary. No separation hypothesis.

## R62a · Native offsets for filtered linear constraints

Fix rational 0<c<1/3. For each t≥1, write M=2^t and k=1+floor(ct). There is an explicit list A_t of M-bit offsets indexed by t+3k+O(log(t+2)) bits such that for every map of rank ≤k from M bits to any binary vector space, **linear** over the binary field, the image of the list is the whole image of the map. A falsifier would give a missing attainable syndrome. Any single offset can be generated on fixed multitapes in O(M² polylog(M+2)) steps.

Choose h=t+k+1 and l=k+1+ceil(log₂ h). Treat z of length M as binary coefficients of a polynomial in GF(2^h). Evaluate it at α, expand to h bits, treat those as binary coefficients of a second polynomial in GF(2^l) and evaluate at β. Write D_{αβ} for this linear map to l bits. Include the offset whose inner product with z is the binary dot product of D_{αβ}(z) with γ, for every h,l,l bit triple α,β,γ. This uses the ordinary evaluation and binary inner product construction, compare [Derandomization, Lecture 10, §3.1](https://www.cs.tau.ac.il/~amnon/Classes/2019-Derandomization/Lectures/Lecture10-FourierSmallBias.pdf#page=6). Here two evaluations control the index length.

On any row space of dimension ≤k, fewer than 2^k nonzero polynomials each exclude fewer than M choices of α. Thus some α preserves dimension. Now fewer than 2^k nonzero polynomials each exclude fewer than h choices of β, so some β also preserves dimension. Every linear functional on the row space therefore extends to a functional γ on the final l bits. This gives all syndromes. Generate fields by the R40c trial of monic factors in time O((2^(3h/2)+2^(3l/2)) poly(t+1)), within the bound since c<1/3. Compute each offset coordinate by evaluating the corresponding monomial using repeated squaring, followed by the second evaluation and dot product. The fields are built once per trial.

**Filtered form.** Let Q have row blocks of sizes M_t through U, and let K_t be its left kernel supported on blocks through t, K_0=0. For any right side b, if dim K_t−dim K_{t−1}≤k_t for every t, there are offsets a_t in A_t and X solving

    QX = b + (a_1,...,a_U).

At step t extend a basis of K_{t−1} to one of K_t. The new rows on block t are independent, since any combination vanishing there lies in K_{t−1}. With all earlier offsets fixed, use A_t to make the new equations orthogonal to the adjusted right side. Earlier equations are undisturbed. At the end orthogonality gives solvability, including for rectangular Q. The external computation scans each list separately and uses elimination. There is no product of list sizes.

## R62b · A high-dimensional obstruction on observed words

Fix d≥2 and C≥1 as integers, c as above and rational 0<η<(1−3c)/2. Use the R57a family with the offset modification below. For each fixed deterministic FP responder, for all sufficiently large q the randomized polynomial experiment produces, with probability at least 1−2^(−m), one of the following on actual calls.

1. A miss, including an invalid response, or an overflow as refined below.
2. A nonzero square in X at fixed Y on the first M_U named witness bits V.
3. At some t a subspace of dimension k_t+1 of functionals on the **first M_t** named bits. For each nonzero functional in that subspace the (d+1)-fold mixed differences over X_i and all d auxiliary blocks have weight >CM_t as i ranges over block t. The same zero and sampled settings of each auxiliary block work throughout.

The negation requires one fixed responder at arbitrarily large q with probability above 2^(−m) of obtaining none of these. The projection uses actual assignments on every call, including calls selecting other scales. No common formula is assumed.

**Trials and overflow.** Retain R57a's payload, scale t, prefix stacking P, block matrix G, product p(Y) and constants. Try all seeds

    G_t(X_t ⊙ p_t(Y)) + a_t,     a_t in A_t.

The ordinary R44 decoding still applies. Additionally fix in advance any deterministic multitape decoder given F, the seed and floor(η log₂ n) extra bits, running in O(n polylog(n+2)) steps and returning an assignment candidate. Try its outputs as well. Round the message length by exact integer powers for fixed rational η. Declare overflow only when the number of names exceeds M_U **and** this extra decoder on the supplied first M_U named bits gives no verifying answer for any of its extra messages. An external check tries all messages. For example the decoder may fill later named bits by repeating the seed and override its first floor(η log₂ n) later bits from the message, sorting names and expanding gaps as in R32a. An acceptable answer can differ from the supplied assignment. Overflow still implies n>M_U² and is possible.

**Proof.** With the R57 notation set B_i(Y)=V(e_i,Y)+V(0,Y), Q=G diag(p(Y))+PB(Y), b=PV(0,Y). Define V=0 on terminal calls only for the probability analysis. At a uniform Y query all slopes and all zeroed corners. If the filtered bounds hold, solve by R62a and query the solution X. Affine agreement V(X,Y)=V(0,Y)+B(Y)X would give a tried seed on the selected scale and contradict verified nonoverflow failure. Otherwise along successive additions of the support of X some derivative differs from its value at zero, giving the square by R51.

If a filtered bound fails, take k_t+1 new basis vectors at such a step t. Every nonzero combination z has highest block t. On T=supp(z_tG_t), nullity gives

    p(Y)|T = zP B(Y)|T.

Write B* for the sum of slopes over all proper zeroed corners, retaining any proper subset of the d strings. For fixed z the predictor zP B* omits one string per summand. Rechecking R57a, if its probability of at most δ|T| errors on T is a, all corners of a random independent two-setting cube succeed with probability ≥a^(2^d) by repeated mean-square inequalities. Their XOR cancels the predictor and leaves a binomial weight of mean |T|/2^d, forced below or equal to half its mean for δ=2^(−2d−1). The exponential moment at −1 bounds this event by exp(−|T|/2^(d+3)). Thus a≤exp(−|T|/2^(2d+3)). Since |T|>(C+4)2^(2d+3) M_t and there are <2^(2M_t) choices per highest block t, a union bound over all z and t costs <1/2. This bound precedes any data-dependent choice of basis.

Outside that exceptional event every nonzero combination has >CM_t nonzero entries of zP(B+B*) in block t. In particular the map z↦zP is injective on the chosen span and gives exactly the stated functionals. Check every nonzero combination, only 2^(k_t+1)−1 of them. If the test fails repeat with fresh randomness, for m attempts in total. The default extension of V is fixed before sampling. Any observed terminal call already ends the experiment.

**Consequence.** Suppose at each Y the projection V is affine in X. Suppose also that for each t,Y the first M_t rows and block-t columns of B+B* have rank ≤k_t. The experiment then forces a miss or refined overflow with the stated probability. This allows arbitrary joint dependence in a subspace that can change with Y. In particular the slopes may be sums of terms each missing a block plus an unrestricted joint term with output in a fixed k_t-dimensional space on that rectangle. The latter sufficient condition keeps the space fixed across corners. The full rank condition alone needs no such consistency. The argument does not bound the rank for unrestricted FP. A label rule equal to the largest trial before offsets plus a fixed vector outside A_U can avoid that scale's trials and retain full mixed rank. This is a label example only.

**Costs.** The v1 table has m=Θ(q log q) bits. The same short trie, U, aligned payload of size O_{C,d}(2^U+log²q), charged fresh accesses, product and matrix computation, named expansion and rewinds of R40c and R57a suffice. M_t≤2√n. One emitter invocation costs T=O(n polylog(n+2)). Its message carries the offset index, decoder flag and optional extra bits. The number of messages is O(M_t^(1+3c) polylog(M_t+2) n^η). Thus

    2^s(s+1)²(n+T)log₂(n+T+2)
       = O(n^(3/2+3c/2+η) polylog(n+2)) = o(n²/(log n log log n)).

R12a pays for the interpreter, resets, verification and inclusive clock. The native program sees no slopes, chosen kernel or response. External usage is O_{C,d}(m²) calls and random bits, plus polynomial time and space for list scans, elimination, checking, decoding and parsing at the fixed responder's exponent.

**Reproduction and review.** In atg run python3 -B verify.py --lean for inherited controls. This Python 3.10+ finite check enumerates all four-row three-column matrices with two blocks and rank increment cap one, each list missing offset 11. Expected and observed output was R62 filtered systems 3276. It checks the algebra alone.

```python
from itertools import product
def dot(x,y):
    return (x&y).bit_count()%2
count=0
# Two blocks each of dimension two, each offset list misses 11.
for rows in product(range(16),repeat=3):
    kernel=[z for z in range(16) if not any(dot(z,r) for r in rows)]
    a=sum(z<4 for z in kernel)
    if a>2 or len(kernel)>2*a:
        continue
    image={x^y^z for x,y,z in product(*[(0,r) for r in rows])}
    assert len({i^u^(v<<2) for i in image for u in range(3)
                for v in range(3)})==16
    count+=1
print("R62 filtered systems",count)
```

Review the scale filtration, simultaneous probability bound, actual projection convention and message exponent. Next test whether the large joint rank can be forced on **selected-scale-only** observations. No implication to H40-SQUARE, NoRef₂ or any independence claim has been established.
