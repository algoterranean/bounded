# R57 · Dense dependence on overlapping sets of auxiliary blocks

R, proposed proofs for independent D and PI review. Use [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), v1, [R12a](cycle12.md), [R40c](cycle40.md), [R44 projections](cycle44.md) and [R51](cycle51.md). Binary arithmetic. No separation premise. The external experiment uses randomness, while the responder and every native table are deterministic.

## R57a · A cube obstruction without degree or fanout bounds

Fix integers d≥2 and C≥1. There are uniform families of valid q-state tables and a polynomial-time randomized experiment such that for every deterministic FP responder, at all sufficiently large q, with probability at least 1−2^(−m) it obtains at least one of the following, with m the common raw table length.

1. An actual miss, including an invalid failure claim, or R44 overflow.
2. A nonzero square in X at fixed auxiliary blocks on actual witness projections.
3. At some scale t, more than CM_t **different** X coordinates i in that block, with a common linear functional on the first M_t projected bits, such that each gives a nonzero (d+1)-fold difference in X_i and all d auxiliary blocks. Each difference uses the same pair of settings (zero and the sampled setting) per auxiliary block. The certificate includes the actual calls.

Negation would give, for one fixed responder at arbitrarily large q, probability above 2^(−m) of missing all three outcomes. This does not require the responder to maintain a fixed formula or selected scale. It uses the observed projection even on calls selecting other scales.

**Construction.** Use the R51 schedule, private X and d auxiliary strings Y¹,…,Yᵈ, independently indexed in blocks of lengths L_t=O_{C,d}(M_t). With M_t=2^t choose the R40c generator G_t of row distance above

    D M_t,     D=(C+4)·2^(2d+3).

Let G be the block diagonal matrix and P the R51 stacking map. At auxiliary setting Y write p(Y) for the coordinatewise product of the d blocks of strings (at index i multiply the d bits with that index). Native trial H is G(X⊙p(Y)). Use v=V(X,Y) of R44, first M_U named witness bits padded by zero. Give invalid replies and overflows arbitrary fixed default projections for the probability analysis only. The real experiment stops at either event.

Form the slope matrix B(Y) with columns V(e_i,Y)+V(0,Y). At each independent uniform Y query all these values and their counterparts at Y_S, obtained by zeroing all auxiliary strings outside S⊆[d]. Write

    B*(Y)=Σ_{S proper} B(Y_S),      Q=G diag(p(Y))+P B(Y).

If Q has full row rank, solve QX=PV(0,Y) by elimination. A valid nonoverflow failure on this new call forces V(X,Y)≠V(0,Y)+B(Y)X, since otherwise all trials match, including the selected one. Adding the support of X in order and comparing successive differences to the slopes finds the square on 0,e_i,u,u+e_i, with u a prefix. All four labels are obtained by calls.

Otherwise choose any nonzero left null vector z of Q. Let t be its highest active block and T=supp(z_t G_t) in that block. On T we have

    p(Y)|T = (zP B(Y))|T.

The functional zP uses only the first M_t bits. Wherever p(Y)|T differs from (zP B*(Y))|T we get precisely the nonzero mixed difference in 3. If there are too few discrepancies, declare this trial inconclusive and try again.

**Probability lemma.** For fixed z put w=|T|, δ=2^(−2d−1). Any vector predictor on T which is a binary sum of arbitrary functions each omitting some auxiliary string has probability at most exp(−w/2^(2d+3)) of making at most δw errors in p(Y)|T. In particular this applies to zP B* without any regularity assumption on the responder.

Indeed if the success set has density a, draw two independent settings per auxiliary string and take all 2^d corners. The probability all corners succeed is at least a^(2^d). At each doubling of a coordinate this follows by conditioning on all other coordinates and using the mean-square inequality on the indicator product so far. XOR over the corners cancels the predictor. On T the remaining target is the product of the d independent differences, hence its weight W is binomial with mean μ=w/2^d. Success throughout forces W≤2^d δw=μ/2. Since E[exp(−W)]≤exp(−(1−1/e)μ), the probability is ≤exp(−μ/8). Taking the 2^d-th root proves the estimate. For related repeated Cauchy–Schwarz methods see [multiparty discrepancy, §8.2, Theorems 8.5–8.6](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/adi-book.pdf#page=112). The vector estimate here was proved directly.

There are fewer than 2^(2M_t) choices for z with highest active block t. As δw>CM_t, the union bound over z and t gives inconclusive probability at most Σ_{t≥1} exp((2 ln 2−C−4)2^t)<1/2. Repeat m times. No unknown circuit is evaluated in this argument, apart from calling the responder.

## R57b · Conditional consequence for low communication

Keep the same native trial and external matrix procedure. Suppose V is affine in X at each fixed Y. For each z and T as above suppose the vector (zP B(Y))|T agrees within δw bits, for every Y, with **one of at most 2^(CM_t) predictors** of the form in the probability lemma. The choice can depend arbitrarily on Y. Then the experiment obtains a miss or overflow with probability ≥1−2^(−m), if it repeats also after extracting a cube. If the conclusion fails, a responder satisfying these two conditions avoids both terminal events too often.

In fact the probability Q has a left null vector is bounded by the same union with an extra factor 2^(CM_t) at scale t. The resulting sum is still below 1/2. A full-rank trial forces a miss or overflow by affinity. A convenient contradiction formulation assumes all calls are nonoverflow failures, so the projections never require default labels. No predictor descriptions are supplied to the experiment. The list condition includes arbitrary number-on-forehead protocols costing CM_t public bits with a fixed predictor of the stated form per transcript. Each party's local contribution may use all but its missing auxiliary string. This allows dense cyclic dependencies of unbounded degree in those strings. It excludes unrestricted joint interaction. In particular p(Y) itself can feed every slope and cancel the entire trial if the condition is dropped.

**Costs and review.** R40c and R51 implement the matrix on a fixed number of input blocks. Replace two strings by d+1, increasing the fixed b in U=floor(log₂ q)+floor(log₂ floor(log₂ q))−b. Total storage O_{C,d}(2^U+log² q) fits. Multiplying d+1 bits per entry after charged reads costs O_d(M_t) extra emitter steps. The old O_{C,d}(n polylog(n+2)) bound, R12a simulation, verification, rewinds, short trie and inclusive clock remain. Overflow still implies n>2^(2U)=Θ_{C,d}(m²). O_{C,d}(m²) external calls and random bits suffice including repetition. Elimination and parsing are polynomial for each fixed responder. The construction gives no upper bound on the full interactions of an arbitrary FP selector. A next test is deterministic rank recovery without listing exponentially many scalar projections.

**Reproduction.** From atg use python3 -B verify.py --lean for inherited checks. This finite diagnostic verifies only the corner cancellation for all proper-support multilinear polynomials on d bits. Observed pairs are (2,8), (3,128), (4,32768).

```python
from itertools import product
for d in range(2,5):
    n=0
    for coeff in product((0,1),repeat=(1<<d)-1):
        def f(y):
            return sum(coeff[s]*int(y&s==s) for s in range((1<<d)-1))%2
        assert sum(f(y) for y in range(1<<d))%2==0
        n+=1
    print(d,n)
```
