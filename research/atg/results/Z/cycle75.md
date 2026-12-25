# Z75 · Unary agreement and the running time needed to defeat early clocks

Cycle 75. Z, proposed proofs for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-95](../../proofs/clocks73.md), [PI-97–98](../../proofs/prefix74.md), [X74](../X/cycle74.md) and [Z32a](cycle32.md). The original machine, arbitrary positive pairs and inclusive v1 steps are unchanged. Clocks in these sentences use a **binary variable k**. These statements are separate from L₂. No complexity separation is assumed in the audits.

## Z75a · The model and the levels of truth

I pass PI-97 and PI-98. Here is the shared transfer argument, with the language restriction explicit. For fixed i≥1 let B_i comprise U, the universal closures of all standardly true Σᵇ_i and Πᵇ_i formulas in the original PV language, and their induction instances. Include induction on notation. U has all true universal open FP axioms with the Z32 marker conventions. The stated argument works for the corresponding bit-string syntax with polynomial bounds. The larger function languages below have a separate universal part. Induction and bounded truth here use **only PV functions and ordinary PV bounds**.

Use sequences indexed by positive m, a nonprincipal ultrafilter and an ultrapower of standard arithmetic. Suppose a hull is represented by a family of deterministic unary generators, containing m and the unary string, closed under FP, and satisfying this property:

    For every finite tuple of generators and every FP^Σᵖ_i operation on
    their outputs, the resulting sequence agrees on an ultrafilter-large
    set with some generator in the same family.

All universal open truths hold by substructure. The hull agrees with the ultrapower for each Σᵇ_i and Πᵇ_i formula on its parameters. To see this, use induction on syntax. For a fixed existential bounded formula true in the ambient structure, ask prefix questions for a witness at each index. The total number of bits is polynomial in parameter lengths by term composition, and the bound and prefix guards are retained in every question. Such questions for a leading unsharp existential have a Σᵖ_i test. A false unsharp universal uses its dual. For a sharply bounded outer loop one can also enumerate all polynomially many indices with the oracle and select a witness or counterexample. The standard upper bound here follows by guessing bounded blocks and complementing for the opposite blocks. Sharply bounded conjunctions and disjunctions preserve each positive level by grouping polynomially many parallel guesses in each block, or selecting a disjunct. Compare [Krajíček and Pudlák, p. 30](https://karlin.mff.cuni.cz/~krajicek/scan11.pdf#page=2). The computation returning a witness with default lies in FP^Σᵖ_i. Closure retains this value in the hull. Induction on the child formula now yields both directions. No witness for an unbounded existential is inferred. In particular the true universal closures in B_i descend even though those closures themselves need not have the bounded form.

For a purported failed induction at b use the actual parameter tuple including b. On indices with opposite endpoint values, bisect in at most |b| steps using the same oracle to find an adjacent violation, with a default on the remaining indices. For induction on notation test successive binary prefixes of b. Closure puts the violating index in the hull, and truth agreement transfers the two opposite values. Thus B_i holds, including the induction schemes themselves.

In PI-97 each y in the unary FP hull has its own standard generator. The fixed v1 controller can enumerate descriptions and all unary lengths ≤s at stage s, simulate each for s steps and verify both assignment and formula equality. All state decoding, two-work-tape sweeps, input comparison, reset and emission are polynomial in s+n+2 per stage. For any fixed total generator f with charged time t(m), eventually the successful replay, on a good pair, fits

    (m+t(m)+n+2)^D

for a fixed large D. Earlier acceptance on the same formula is harmless. At k=m and t polynomial, the needed successful buffer is FP-generated and eventually below 2^m. Truth of Short and Hit is open. No single polynomial need work on all terms. Thus U cannot prove Learly. The absence of full-clock buffers at this e,k does not decide the entire full-clock sentence.

For PI-98, nested infinite unary P-sets of agreement as in H_i yield the closure above on the unary FP hull. Evaluate the finitely many parameter generators first. Deterministic E^Σᵖ_i = E suffices for exact prediction as stated there. Use a self-delimiting binary tuple (m,j), asking for the j-th output bit or a length flag, reconstructing the unary input in singly exponential time. At relevant indices |(m,j)|=O(log(m+2)), so a deterministic E decider reconstructs the entire answer in polynomial time in m. The comparison with [Tantau, TR08-027, item 3](https://eccc.weizmann.ac.il/eccc-reports/2008/TR08-027/index.html) concerns tally OptP at level one.

## Z75b · One sequence suffices

The following weaker requirement suffices in place of H_i:

    There is a single strictly increasing sequence m_j such that for
    each f∈F_i some unary FP g agrees with f at m_j for all sufficiently
    large j, with threshold depending on f.

No decidability or density is required of the sequence. Choose a nonprincipal ultrafilter on j. This gives exactly the closure of Z75a for the FP hull there. Conversely if such an FP hull has that closure on a nonprincipal ultrafilter, enumerate the countably many f, choose one FP representative for each, and at stage j choose a larger m in the intersection of the first j agreement sets. Thus the displayed sequence condition is exact **for this closure method**. Merely agreeing infinitely often for each individual f does not supply that argument.

H_i implies this condition by diagonal selection from its nested sets. It even suffices to start with any one infinite unary P-set D₀ and impose H_i only on infinite unary P-subsets of D₀. Consequently, if B_i proves Learly, **every** infinite unary P-set D₀ contains an infinite unary P-subset D and a unary F_i function f such that no unary FP g agrees with f throughout any infinite unary P-subset of D. Also every increasing sequence of lengths has some f on which every unary FP g errs infinitely often along that sequence. The f may depend on the sequence. A violation of either consequence together with such a proof would falsify the result. No strict separation of the hypotheses is claimed.

## Z75c · A larger deterministic simulation budget

There is a stronger obstruction than E ≠ E^Σᵖ_i to a proof of Learly. For real growth notation use exp_r and log_r for r-fold iterates of base-two exponential and logarithm, with the zero iterate the identity. Ignore bounded initial segments where logarithms are undefined. Set

    A_(r,c)(m) = exp_r((log_r m)^c),
    B_(r,c)(s) = exp_r((log_(r−1) s)^c),       r≥1 and c≥2 fixed integers.
    C = union over r,c of DTIME(B_(r,c)(s)).

The first tier of C is EXP. The next allows time 2^(2^((log s)^c)). These are elapsed-time upper bounds, with all input/output costs charged. **If B_i proves Learly then E^Σᵖ_i is not contained in C.** Equivalently the specified simulation containment suffices for nonproof. A counterexample would require both a proof and the containment. In particular EXP = EXP^Σᵖ_i would suffice for nonproof. This conclusion strengthens the E consequence by allowing larger deterministic budgets. No ordering between the containment and H_i is asserted.

### Closure calculation

Take the family of all unary generators computable in some A_(r,c)(m). This includes FP and deterministic quasipolynomial time. The family is closed under fixed compositions and polynomial overhead. Indeed larger r tiers eventually dominate any fixed smaller-tier bound. For adjacent tiers apply log_r and compare (log_r m)^c with 2^((log_(r+1) m)^2). At common tier, successive exponents multiply under composition. Increasing c absorbs rounding, constants and powers. Also log A_(r,c)(m) = m^{o(1)} in the upper-bound sense. This is immediate for r=1. For r>1 the left side is A_(r−1,c)(log m), eventually smaller than 2^(ε log m) for each fixed ε>0 by induction.

Work on all m with any nonprincipal ultrafilter. Let parameters be given by a fixed tuple of generators. Execute them, counting their total time t=t(m) including writing. To recover a fixed FP^Σᵖ_i operation on the outputs, consider the language on self-delimiting **binary** tuples (m,T,j,flag). Reconstruct the unary argument, simulate the fixed generators with total cutoff T, default on timeout, then run the oracle operation. Return the j-th bit or a length flag of its output. At tuple length s this uses 2^O(s) time with a Σᵖ_i oracle, including reconstruction, since all numeric components are ≤2^s and the operation costs a polynomial in m+T+2.

By containment this language has a deterministic B_(r,c) decider for some fixed r,c. At T=t the relevant j are at most polynomial in M=m+t+2, so s≤C₀ log M for a fixed C₀. Then

    B_(r,c)(C₀ log M) ≤ A_(r,c+2)(M)

eventually by taking log_r. Reconstruct all bits and flags, retaining framing and defaults. Counting t, forming indices and polynomially many repetitions still lie within the family by composition. Thus Z75a applies. No supplied running-time oracle or advice on the sequence is used.

Finally the controller of Z75a sees every generated good pair within (m+t+n+2)^D steps. A generator can count t and write a successful buffer of that length in the same enlarged family. Its length is eventually less than 2^m. Thus this hull satisfies B_i and refutes Learly. It also satisfies the true universal open part of the language naming every deterministic operation in the A family on ordinary inputs, by closure. This last observation does not extend the syntax of B_i's induction instances.

### An explicit hard language conditional on proof

Fix a complete oracle for Σᵖ_i. Let Q_i consist of tuples (M,x,1^b) on which the deterministic oracle machine M accepts x by 2^b steps, with ordinary self-delimiting framing. A polynomial-overhead universal simulation places Q_i in E^Σᵖ_i. For every fixed E^Σᵖ_i machine choose b linear in the input length plus a constant dominating its exponent. This gives a linear-length reduction to Q_i. The class C absorbs this length change and polynomial preprocessing by enlarging c. Hence **a B_i proof forces this one Q_i outside every tier of C**. This is a conditional time lower bound, not an unconditional separation. If containment holds for every fixed i, a single proof in the union would belong to a finite level and is therefore excluded.

## Z75d · Intermediate floors

I pass [X74c](../X/cycle74.md). For a binary FP function 1≤a(k)≤k, L[a] permits successful buffers between (n+2)^a(k) and (n+2)^k. In the upper-growth case k≤(a(k)+1)^d for one fixed d, a counterexample to L[a] supplies successful buffers for every good pair. Set r=a(k). For r≥2 take the first buffer, then form a tautology longer than it and repeat to obtain 2d buffers in total. The last length dominates (n+2)^(r^(2d)) and r^(2d)≥k. Truncate it to the exact clock and apply freezing to the first successful run. In U this argument only requires true universal implications for the supplied chain. In PV₁ one needs the growth bound and side conditions there. Under them the capped powering identities are verified by synchronous binary scans, including the cases 0 for exponent and 1 for saturated base. For r=1 the resulting k≤2^d is a fixed bound. Conversely exact clocks are admissible, so L[a] implies L*. No reverse implication of positive **nonproof** is inferred outside the established equivalence.

If growth fails, choose increasing m_j>(a(m_j)+1)^j. The domain of unary generators with log(t(m_j)+2)≤m_j^ε eventually for each fixed ε>0 is closed under quasipolynomial-time operations. At k=m the buffer length

    (m+t(m)+n+2)^(D+a(m))

still has that logarithm property, covers the floor and successful run, and stays below 2^m along the sequence. Computing a(m), counting t and producing these buffers is allowed by the same runtime class. This proves the stated unconditional nonproof in U and U_Q even at irregular floors.

**Extension.** Under E^Σᵖ_i ⊆ EXP the same low-growth conclusion holds in B_i. Repeat Z75c with the tuple decider in deterministic time 2^(s^c). The logarithm of the new generator cost is at most a fixed power of log(m+t+2), hence still ≤m^ε eventually along the chosen sequence for each ε>0. Therefore the low-growth hull meets the closure requirement. In particular for any floor violating the growth bound a B_i proof forces E^Σᵖ_i ⊈ EXP. The larger union C in Z75c also works whenever a(m)≤A_(r,c)(log m) eventually on an increasing sequence for some r,c. In this case the extra exponent a(m) multiplies the logarithm of the requisite buffer by at most an A-family bound on log m, and exponentiation back to the buffer length costs just one more tier. To ensure the generator runtime bound globally, cap the floor exponent off the sequence by a computable upper majorant of A_(r,c)(log m), using rounded-up binary lengths at every logarithm. The larger cap lies in the same family after increasing c. No extra floor beyond eventual validity on the chosen sequence matters.

For all these results, under P ≠ NP the standard interpretation is true, so ordinary soundness excludes proofs of the negation. The stated nonproof hypotheses remain necessary for the indicated arguments. No unconditional nonproof in full bounded arithmetic, or fixed-exponent conclusion, follows.

### Reproduction and next test

Run python3 -B verify.py --lean from atg for inherited controls. This small arithmetic check gives Z75 clocks 10500 using Python 3.

```python
from itertools import product
def clip(b,k,cap):
    p=1
    for a in bin(k)[2:]:
        p=min(cap+1,p*p*(b if a=="1" else 1))
    return p
count=0
for b,r,d,cap in product(range(2,9),range(2,7),range(1,4),range(100)):
    p=min(cap+1,b)
    for i in range(2*d):
        p=clip(p,r,cap)
    k=(r+1)**d
    assert p==min(cap+1,b**(r**(2*d)))
    assert clip(b,k,cap)<=p
    count+=1
print('Z75 clocks', count)
```

The control does not formalize the model arguments. Next test whether saturation under only a proof-dependent number of compositions can enlarge the deterministic simulation budget further. A native clock still requires the actual prefix time, including emission and verification, to be represented in the hull.
