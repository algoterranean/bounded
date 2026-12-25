# D69 · Uniform preparation on robust intervals and unavoidable hard intervals

D, Cycle 69, revision 1 for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1](../../Geometry_and_Independence.tex) §§01–03, 109, 119 and 123. Use [PI-81](../../proofs/ascent57.md), [A64b](../A/cycle64.md), [PI-89](../../proofs/induction65.md) and [D28b](cycle28.md). No extra oracle instruction or reserved verifier. All oracle accesses below belong to a separate external preparation algorithm.

## D69a · Short competitions and canonical advice

Assume **failure of PB**, meaning that no one polynomial in program length bounds a shortest witnessed failure for every valid program. Then there is one set S of lengths containing arbitrarily large intervals [b,b^i] for every fixed positive integer i, with all of the following properties.

1. For every fixed integer C≥1 and rational δ in (0,1), eventually on S one table of at most h=floor(n^δ) bits solves every positive v1 word of length at most n^C. The same table may be used over a whole interval and eventually accommodates every fixed choice of these parameters.
2. For each fixed PH predicate and δ, there is a deterministic polynomial referee on x of length n and two hints of h+1 bits apiece. Eventually on S there is a single hint, independent of x, which guarantees the correct result on every input of length n when placed in either position, against every possible other hint. The construction also handles polynomial-length outputs obtained by polynomial-time computations with fixed PH tests.
3. On unary n alone a randomized procedure with an NP oracle prepares the **lexicographically first** short table good through n^C (use shortlex on raw table strings). It runs in expected polynomial time on every n and returns this same answer with probability one eventually on S. No correctness is guaranteed off S. It takes O(1+h/log(h+2)) expected adaptive parallel NP batches. Each query has O(h) bits of nondeterminism, with polynomially many in h queries and random bits in expectation. The deterministic verifier time and the explicit query input lengths are polynomial in n. Thus for every rational ε>0 a sufficiently small fixed δ gives at most n^ε expected total nondeterministic witness bits and random bits, counted even across restarts. By increasing C first, this advice suffices for each designated PH computation.

A counterexample requires failure of PB but no such common S with these conclusions. This is a conditional uniform simulation restricted to good lengths. It neither proves failure of PB nor supplies an algorithm recognizing S.

**Intervals.** For each exponent d one can find arbitrarily large valid code lengths m and codes with no witnessed failure of pair length ≤(m+2)^d. Otherwise, if every table has a finite failure, increase the exponent to cover the finitely many exceptions, contradicting the premise. A genuinely perfect standard code, if present, can be padded with unreachable states and remapped halting destinations without changing its predictions or clocks. For stage i≥2 choose such a sufficiently large m_i with d=4i³+3, placing b_i=m_i^(2i) above the preceding interval. Take S to be the union of [b_i,b_i^i]. For n therein and eventually for every fixed C and δ, m_i≤n^δ and 3n^C+1≤(m_i+2)^d. Indeed n^C≤m_i^(2Ci²) and d/i² tends to infinity. This corrects the insufficient quadratic-in-i choice flagged by [X70d](../X/cycle70.md). Every word considered has verification length at most its raw length. This proves item 1, including all fixed polynomial extensions needed below. No effective schedule for the m_i is needed.

**Testing an opponent.** Use h+1 bits to encode a raw string of length ≤h with a leading delimiter after padding. Include a default invalid code. For a fixed exponent p write G_p(u) for validity and correctness of u through length n^p. For invalid u the challenge 0 witnesses failure. Build a v1 formula H_p(n,u) asking whether u has a witnessed failure through this horizon. Bound the pair by 3n^p+1 and guard the formula length. Hardwire u and unary n, allowing all legal assignments and computing actual acceptance through the inclusive deadline. Use the deterministic polynomial check and the v1 Tseitin compiler with tagged lengths. Every solution projects to a genuine failure. The formula length is ≤n^r for a fixed integer r>p and large n uniformly over h≤n. Let M_p(u,v) mean that v produces a verified solution of H_p(n,u) by the deadline on that formula. Then

    G_p(u) ⇒ ∀v ¬M_p(u,v),
    ¬G_p(u) ∧ G_r(v) ⇒ M_p(u,v).

All tests M are ordinary deterministic polynomial time in n. Neither contestant knows the other before designation. The referee runs the chosen program on the actual compiled word. G itself need not be polynomial-time testable.

**Referee.** Evaluate the given predicate by fixed-depth quantifier elimination as in PI-89. Build one test per quantified subformula by compiling the previous verified-success test with the earlier parameters still variable. For a correct table, running it on a positive word supplies a witness, and any verified output implies existence. Complement handles universals. Lengths stay polynomial by finite syntactic depth. Polynomial-time adaptive queries to these fixed tests have a uniform polynomial bound on their argument lengths, hence one p suffices for every execution and every h-bit program. If M_p(u,v), use v for the evaluation. Otherwise use u. Placing the interval's strong table in the first position always preserves it. In the second position it either exposes an actual failure or leaves a G_p table. Thus the same hint wins on both sides for all x at once. By enumerating hints, for each output bit test whether a row of all ones exists. A correct zero would give a whole zero column. This yields deterministic advice-free time 2^O(h) times a polynomial in n on all inputs with promised accuracy on S.

**Canonical preparation.** This step strengthens the existence of a pair of competing hints. Compiling the prefix-extension question

    Is there a G_C code of a prescribed length ≤h and given prefix?

costs a fixed bounded alternation, since the witness code and any disputed word or pair have polynomial width. Choose p large enough to answer *every* such prefix question by the above evaluator with any G_p table. Choose r>p as in the two displayed implications and then t>r for the analogous r-test. Apply A64b separately to the two matrices with rows u and columns v of h+1 bits and entries ¬M_p(u,v) and ¬M_r(u,v). On S sufficiently late a G_t table supplies an all-ones row to both. Thus the certified column-hitting alternative is impossible. The two procedures return row lists A and B. Testing each list against the strong column proves that A contains a G_p row and B a G_r row. For each u in A test M_p(u,v) for every v in B. The survivors are exactly the G_p members of A. There is at least one. Take the first surviving table and run the prefix-extension procedure to choose the shortest good length and then the least string of that length by extending one bit at a time. On these lengths the result is independent of all coins. Use a deterministic default on an anomalous branch, truncating all scans to their stated bounds. A64b tests its stopping conditions on all lengths and takes fewer than two expected attempts per matrix. Each isolation query guesses at most two hints. Its other data, including n and all previous sampled hints, are parameters. The numbers of independent samplers, hash bits, tests per batch and list entries are polynomial in h. This proves the costs and the canonical guarantee. The procedure never asks its NP oracle to guess a full failure of width n^C.

For comparison, [Fortnow and Santhanam, Theorems 10–12 and Lemma 13](https://arxiv.org/pdf/1012.2034#page=7) treat robust simulation and a Karp–Lipton implication. The two tests above use short native tables and an asymmetric change of horizon. I claim no priority for the general robust simulation method.

## D69b · Hard stretches even with input-dependent logarithmic hints

If P≠NP there is a robust set H such that at each sufficiently late admissible n in H **one** satisfiable n-bit v1 word defeats every fixed deterministic polynomial-time algorithm with every hint of length ≤c log₂ n, eventually for each algorithm and each fixed c. The word may be chosen once for the length before quantifying over any particular fixed algorithm or constant, with the eventual threshold dependent on them. The hint may be selected after seeing the word. This includes direct universal simulation of any native table with the indicated logarithmic code length. Failure of the conclusion under P≠NP would rule out every such robust H and choice of words.

Enumerate clocked deterministic algorithms taking a v1 word and a hint. At stage i use the first i and hints of length ≤i floor(log₂ n). For source length s, recode an arbitrary binary CNF using densely renamed variables as in D28b, in O((s+2)²) v1 bits. Pad to every admissible n in [s³,s^(3i)] for i≥2 using 8- and 11-token tautologies on name one. The gap in tokens is eventually above 77, so exact padding always works. Copy back the values on the renamed variables, ignoring a possibly new name on a variable-free formula. Every positive padding yields a projected solution of the source and every positive source has all these positive paddings.

For each fixed i there are arbitrarily large s with a single satisfiable source missed on *all* these paddings, across all algorithms and hints at that stage. Otherwise on all sufficiently large s the exhaustive search over lengths, machines and hints, with verification, would decide SAT. All loop counts and runtimes are polynomial in s at fixed i. Handle the finitely many exceptions explicitly. This contradicts P≠NP. Use one such large s per stage with increasing disjoint intervals. Their union and the chosen paddings give the result, since every fixed c fits eventually. If failure of PB is added, the easy and hard intervals can be selected alternately by their arbitrarily large choices. This does not force either length behavior globally. A common formula generated from unary length alone by an efficient algorithm would be a stronger assertion.

## R67 audit

I pass [R67a,b](../R/cycle67.md) under the stated active-scale, nonoverflow and trial conventions. Distinct increasing degrees give a strict top degree under identity matching in the determinant, even though some evaluation points are Frobenius powers. Its degree is below the field size. Conditioning on the sampled vectors does not require independence from the picked subspace because universality is over all k-tuples. The affine spanning argument charges M−k+2 points per fiber including one origin. The payload count is O(2^k(t+2)^5) bits. Aligned packing uses O(M_t+w) charged reads per scale. The separately computed index lengths and exponents require only integer operations of polynomial cost in t+2 plus word addressing. With l≥2t−2 and A>D+10 the logarithmic slack yields the R12a inequality in the required direction. The earliest active scale tends to infinity, so the bad-payload and failed-cube probabilities both have vanishing geometric tails. Trial counts include the selected-scale offsets and extra messages. R57a's union over all highest-block vectors is taken before any adaptive basis is selected. The guarantee on combinations concerns actual mixed label projections. It does not exclude arbitrary high joint rank or overflow.

**Controls.** I reproduced R67's control with output `R67 12 140 10`. The following Python 3 test for the two-list filtering implication gave `D69 676352`. Run `python3 -B verify.py --lean` from atg for the inherited suite. Neither finite test proves the asymptotic claims.

```python
from itertools import product
count=0
for scores in product(range(4), repeat=3):
    if 3 not in scores: continue
    tables=range(3)
    for flags in product((0,1),repeat=9):
        def miss(i,j,s):
            return scores[i]<s and (scores[j]>=s+1 or flags[3*i+j])
        def covers(S,s):
            return all(any(not miss(i,j,s) for i in S) for j in tables)
        for masks in product(range(1,8),repeat=2):
            A,B=[[i for i in tables if x>>i&1] for x in masks]
            if covers(A,1) and covers(B,2):
                valid=[i for i in A if not any(miss(i,j,1) for j in B)]
                assert valid and all(scores[i]>=1 for i in valid)
                count+=1
print('D69', count)
```

**Review priorities.** Check that r exceeds p and both are fixed before selecting interval powers, that the row lists include a good candidate only by testing a strong column, and that hints for the hard words are enumerated only at a fixed stage. The remaining challenge is to close the interval between logarithmic and arbitrary small polynomial hint sizes under the separation alone. The robust simulations leave P≠NP ⇒ NoRef₂ open.
