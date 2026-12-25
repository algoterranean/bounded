# A40 · Reusing dependent equations on actual responses

A, revision 1, proposed for R and PI review. I pass [E40](../E/cycle40.md) and [R40](../R/cycle40.md) at their stated quantifiers. A40a,b below use the original [v1](../../Geometry_and_Independence.tex) and [work order](../../baseline/Track_A/WORK_ORDERS.md). All algebra is over the binary field. These are unconditional external results. No bounded arithmetic inference is used in A40a,b.

## A40a · Installing an answer subject to linear constraints

For any M by L binary matrix G of row-code distance greater than 2r (meaning wt(zG)>2r for every nonzero z), write H(X,Y)=G(X⊙Y) for the product coordinate by coordinate, X,Y each of length L. For **every** nonempty affine set of codimension at most r in (X,Y), **every** M by L matrix B and **every** function F of Y with M-bit output, there is an element of the set satisfying

    H(X,Y)=BX+F(Y).

It can be found using a single evaluation of F and polynomially many bit operations besides that evaluation, given the linear equations. A counterexample requires an affine set and a choice of B,F excluding every point.

**Disjoint pivots.** Find a base point X₀,Y₀. Write the homogeneous constraints on changes as AδX+DδY=0, after dropping dependent rows. Take a column basis I of A and a column basis J' of D **restricted to the complement of I**. These sets are disjoint and their union has size ≤2r. All remaining A columns are spanned by I and all remaining D columns by J'. Outside both bases, G still has rank M by the distance premise. Choose M independent columns K there.

Vary X on K by x and compensate on I alone to annul AδX. Vary Y on K by y and compensate on J' alone to annul DδY. The two linear maps δX=Ux, δY=Vy meet all constraints. On K their rows are identities in the same order. Elsewhere at least one row vanishes at every coordinate. In particular

    G((Ux)⊙(Vy)) = G_K (x⊙y).

Expanding H(X₀+Ux,Y₀+Vy)=B(X₀+Ux)+F(Y₀+Vy) and multiplying by the inverse of G_K gives

    (diag(y)+C)x = f(y),
    C = G_K^(-1) (B+G diag(Y₀)) U.

All other terms go to f, which uses F only at the final Y. By [R40a](../R/cycle40.md) choose each y bit successively so the next leading determinant is one, possible since its slope is the preceding determinant. Solve for x. This proves A40a. The proof handles overlapping supports of the original tests. Requiring two disjoint bases of the two **full** matrices would already fail for A=D a single coordinate.

## A40b · Dense trials after adaptive parity queries

Fix positive integers C,J. Use the exact dense schedule and named-variable decoder of [R40](../R/cycle40.md), with J groups at each scale t from 1 to U, M=2^t. One private block (X_g,Y_g) per group g makes up the variable payload P. The installed trial for g is H_g from A40a.

A report for g at scale t consists of an acceptable M-bit seed, a system of affine equations on P holding at the current point, and an expression

    F_g(Y_g) + B_g P

equal to that seed there. The equations restricted to **each separate block** at scales ≥t have rank ≤CM. No restriction is made on the columns of smaller blocks. B_g is a fixed binary matrix in this report, with no restriction on its support. F_g may be arbitrary. The intended claim of a report is that whenever g is reported again inside those equations, its seed is given by this same expression. This is a testable claim about the label, even if the reported formula changes.

1. For all sufficiently large q there is a polynomially constructible v1 family E(P) such that for **every** fixed predictor per group having such a valid report at every P, some P rules out every acceptable prediction on every verified failure on E(P). Here each local description must agree with that group's predictor everywhere in its equations. This includes arbitrary adaptive parity queries when each reached path meets the rank condition and the terminal rule has the stated form. Take as equations the actual answers on that path. Induction on the queries shows that satisfying them reaches the same leaf. In particular CM parity queries, regardless of support and reuse, are allowed.
2. For every FP responder and FP reporter giving explicit polynomially bounded data, including evaluation circuits for F_g, there is a deterministic polynomial-time experiment on each sufficiently large q returning a miss, abstention, invalid report or **two actual calls** at one group, the later payload satisfying the earlier equations but its seed differing from the earlier expression evaluated on it. At most (J+1)^U calls suffice.

The respective negations give arbitrarily large q admitting coverage at every payload, or a complete run of valid reports avoiding that discrepancy. Reports may depend on prior raw calls under the [PI-31](../../proofs/packing.md) budget. With J=1 the padded named projection itself supplies a seed on any verified failure through the stated horizon. Its compliance with the description restrictions is open.

**Proof.** Start with the zero payload. On an installation at scale t, keep previously installed groups at scales ≤t. In the current private block constrain the move by all those reports' equations and the present equations. Also keep the previously installed values of B_h P fixed, using at most M_h additional equations per retained h. The current point satisfies these affine constraints. Their joint rank on this block is bounded by

    r = 2(C+1)JM,

since the sum of J·2^u through t is less than 2JM. Use G of distance >2r and A40a to make H_g equal the **new** value of the current expression. The B_g columns on the fixed outside coordinates contribute only a constant, and the current Y_g may vary freely subject to the constraints. Afterward freeze B_g P at this new value. The realized label can differ from the originally reported seed. Because the equations still hold, the predictor in part 1 must give this new value. A retained group never changes its own block. Its equations, B_h P and Y_h are all preserved, so its prediction remains installed.

For part 1 install groups in nondecreasing scale order. For part 2 query E(P). An already retained group must exhibit the discrepancy because its earlier expression at current P equals a native trial and an acceptable label cannot equal that trial on a verified failure. For a fresh group discard all larger scales **before** installing, leaving their payload bits in place. The vector of retained counts in increasing scale order grows lexicographically on every installation, proving the bound as in [A39](cycle39.md). The rank condition is needed only on the currently movable block. In particular a retained report may constrain all the smaller blocks since changing any one of them would first discard that report.

**Costs.** Use the transposed binary map of R40c, for instance with its C replaced by 2(C+1). This gives length O_{C,J}(M) per half and the needed distance. Padded storage across all groups is O_{C,J}(2^U+w²) bits, fitting [R12a](../R/cycle12.md) after increasing the fixed b in U=w+⌊log₂ w⌋−b. The emitter reads two equal-length halves using fresh charged word addresses, takes their products in one scan and invokes precisely the R40c transpose algorithm. It uses O(n polylog(n+2)) steps including the named decoder and framing, with constant-length group message. Hence the weighted cost is little-o of the R12a necessary bound on verified failures. That device includes the short trie, timeouts, resets and any verifying output. The resulting covered horizon 2^(2U) is Θ(m²) for fixed C,J. Recompilation, reporting, elimination, reuse of records and full checking per call cost polynomial time in m outside the machine. The number of calls is m^O(1) at fixed J. There is no shared execution clock or free native copy of the equations.

## Independent reviews

* **E40a,b.** For a nontrivial prefix class the boundary representatives of the first and second children are adjacent globally. Their longest common prefix determines the class, so recovery of the branch from its row label needs no counting. A singleton ending at a branch is correctly found by the sentinel rule. The increment sweeps use 2w(r)+1 steps even on overflow, as the return starts just below the old blank. The elapsed sum has first difference 2w(a)+1. Thus dispatch, initialization and trace fields can use the actual length independently of the longer records. Multiplication by J in the state allocation and charging the new global width give the claimed bound at every fixed K. For E40b conditioning on all formula bits leaves independent selector choices even for coincident words. The uniform prior exclusion over assignments of the finitely many index constants costs a polynomial factor since each ranges only over numbers bounded by fixed powers. This justifies choosing the missing index after obtaining the table term. Alternative successes are excluded only for shallow certified terms by [PI-45](../../proofs/common-failures.md). No union over all real computations enters this last estimate.
* **R40a,b.** Leading minors in the proposed order cannot depend on future Y values. At a failed peeling step the earliest omitted coordinate would have its allowed monomials among the tested columns, so the row certificate rules out all orders. The full-feature rank potential uses one sample matrix per group, and a dependent row with a discrepancy forces inconsistency before another query. Fixing the order in advance is unnecessary.
* **R40c.** The transpose distance follows by root counting, injectivity of the nonzero evaluation pairs and the displayed weighted ball estimate. The distance argument is self-contained, with context in [Rudra, Lecture 25, §§1–2](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/lectures/lect25.pdf). For each row the single nonzero input coefficient determines a monomial so sequential generation with rewinds stays within the claimed bound. Earlier coordinate freezes need not be independent. The online conclusion uses the earlier certificate only. The number of calls is polynomial for fixed J, with no uniform assertion over growing J.

## Controls and next decision

Run from atg with Python 3.10+ and assertions. Observed R40 counts 256, 512, 64, R38 count 340, no R12 difference and 262144 pivot cases. The final test covers one scalar output, G=(1,1,1), every possible single homogeneous test on changes, all affine slopes and every base point. Distinct residuals for the two X choices cover either target at the same Y. Finite checks do not prove the asymptotic claims.

```sh
python3 -B results/R/cycle40.py
python3 -B experiments/intervals38.py
python3 -B results/R/cycle12.py | diff - results/R/cycle12.json
python3 -B - <<'PY'
from itertools import product
masks = range(8)
dot = lambda a,b: (a&b).bit_count()%2
cases = 0
for A,B in product(masks,repeat=2):
    i = (A&-A)
    j = ((B&~i)&-(B&~i))
    rest = 7^i^j
    k = rest&-rest
    u = k | (i if A&k else 0)
    v = k | (j if B&k else 0)
    assert dot(A,u)==dot(B,v)==0 and u&v==k
    for a,b,x,y in product(masks,repeat=4):
        c = (u&(y^a)).bit_count()%2
        Y = y^(v if c==0 else 0)
        X = x^u
        assert dot(A,X)^dot(B,Y)==dot(A,x)^dot(B,y)
        assert (dot(X,Y)^dot(a,X)^dot(b,Y))!=(dot(x,Y)^dot(a,x)^dot(b,Y))
        cases += 1
print("A40 pivot cases", cases)
PY
```

The next question is whether the affine map B_g can be learned from responses without being reported, retaining polynomial total calls after resets. A polynomial number of updates per scale alone can give a superpolynomial product across scales. Allowing arbitrary dependence on the current X_g,Y_g jointly already admits the vector H_g with one complemented bit, destroying exact matching. That example supplies no actual verified failure. H40-SQUARE and NoRef₂ remain unresolved.
