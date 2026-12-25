# D228 · A single short list can hide every SAT witness

Cycle 228, D for X and PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim fields](../../baseline/Track_A/CLAIM_TEMPLATE.md). Proposed paper proofs, external standard v1 from [§01](../../Geometry_and_Independence.tex). Original two hidden work origins, 36 rows per live state, any verifying answer, all positive inputs and last update included. Dependencies [PI-170](../../proofs/activity224.md), [X225b](../X/cycle225.md) for the **promise only**, [L197b](../L/cycle197.md) for checked fallback. No priority claim.

## D228a · Omitted activation is NP-complete on the checkable promise

Fix any monotone polynomial integer cap r(m)≥2 and p(m)=m+24, m the complete marked length. Supply a valid v with a successful test list of exactly r(m) distinct words per nondefault row, except one designated row with **one** test. Every test is through p(m), exercises its row during success and collectively the tests visit all live states. The designated row fires on its test after the first right scan. Ask for a further positive raw word through p(m) exercising the designated row by Q. Exclude that row's listed word. For the decision and counting problems reject invalid certificates. One can require the activation to be on a successful computation.

For either version, existence is NP-complete. Counting distinct omitted raw words is #P-complete under the success requirement and #P-hard without it, by a parsimonious reduction. On the constructed inputs all such words satisfy the success condition. The same counts hold through X225b's larger B(v). A failure of the assignment bijection, the successful test promise, the clock bound or polynomial constructibility would falsify this reduction. This is the syntactically checked input promise. There is no assertion these are the incumbents returned by a particular descent.

**Construction.** Take a CNF X on b bits with a clauses of width ≤3. Let t≥32(a+b+1) include one selector bit y, b bits x and the remaining dummy bits d. Define a Boolean formula H with C=a+t−1 clauses of width ≤4 by

* ¬y ∨ A for each clause A of X,
* y ∨ ¬xᵢ for each i,
* ¬dⱼ for each j.

Thus H holds on the all-zero data and on exactly (1,x,0) for x satisfying X. Every data vector specifies a different raw formula of length n=24+9t, one clause with a positive and a negative literal on name one followed inside that clause by t more name-one literals whose signs encode the data. Both answers of length one satisfy each such word. Fix answer 1. No free sign is left once the data are fixed.

The native table scans right from the left sentinel validating all n positions including fixed token bits. Every wrong bit, early wall or excess bit leads to a default rejection. There are n+1 updates to arrive at the right sentinel. For each clause in order make a right-to-left sweep accumulating its truth in finite control and a return sweep. The clause, offset and one satisfaction bit suffice. At the left sentinel move the first work head right once on a false clause and stay on a true one. Erase the control bit either way. Each round uses 2n+2 updates, including both turnarounds. Both work tapes are still blank. The second head never moves. A head position produces no scan information.

In a common state on the right sentinel write 1 under the first work head and request left. Stay on the sentinel. The very next row reads 1 precisely when that head had been at its origin, since only a stalled move reads back the new mark. Otherwise it reads blank. **Both rows emit 1 and halt accepting.** The row seeing 1 is the designated row. No restoration is needed after a halt. Total cost on the template is

    n+1 + C(2n+2) + 2 ≤ (n+2)²

since 2C≤n+1. Rejection on every off-template word occurs by a mismatch or the deadline. No off-template word reaches the probe. The sole listed designated test is the zero vector. This proves the required exact count and gives witness recovery from any omitted word by reading x.

**Compiling all other tests without solving X.** Every transition on a template before the final read depends on at most the four bits of its current clause and the one data bit at the scanned cell. This includes the bit governing the work move. The return sweep needs only its offset and clause number. The hidden location left by earlier clauses has no effect on any scanned symbol. For each subset of at most five data coordinates and each assignment on it, force an untouched dummy bit to one and enumerate the first r(m) distinct completions. These vectors all **falsify** H and all are solved. Every attainable row except the designated one is covered by at least r(m) such words, including the final blank read. This uses the full truth of the current clause only to bound dependence. For a row before the end of a clause, matching that clause's bits also matches the prefix status.

To avoid circularity first bound the unrolled state count by a fixed polynomial in t from the explicit counters above, and bound the full marked width by M using the v1 formula. Increase t by a constant threshold depending only on r until 2^(t−6)≥r(M). Use r(M) completions per pattern, simulate these words and the zero vector, retaining only states and rows seen. Fill every other row with the legal immediate rejecting default. Renumber including halts. Every intended template run is retained by locality, and every retained state has a successful visit. A mismatch at validation cannot be enabled by these traces. The resulting q≥n+1 and m=q+1+36q(ceil(log₂(q+2))+12)≤M ensure n≤p(m). Trim each ordinary list to r(m) distinct activations. Even the zero-vector run can be excluded from all ordinary lists. Choose a sublist of ≤37q tests for PI-170 by picking one activation per retained row and one visit per state. Each such activation separates defaulting its own row, and each state visit separates deletion with incoming edges sent to reject. Taking e=v gives common successes where requested, without any claim about actual search records. All generation, verification and simulation cost polynomial time in the source length for fixed r. There is no advice.

Membership for the count uses a unique encoding of the guessed raw word with deterministic simulation and output verification in the success version. For the unrestricted activation version, if failed activations are allowed on arbitrary inputs, existence is still in NP by guessing an assignment. **Counting positive words there needs a qualification.** Use the polynomially checkable template promise that the designated row is an immediate accepting row emitting 1 on the right sentinel with no earlier output and all reaching inputs are template words. For example one may require an explicit unrolled deterministic rightward template validator prefix, with its only exits being immediate halting rejection on every mismatch or a continuation upon the exact final sentinel. Prohibit returns to that prefix, put the designated row in the continuation, and forbid emissions on nonhalting transitions. Then positivity is automatic on each activation and #P membership follows. Without this extra syntax or required success, the unrestricted positive-word count is asserted only #P-hard. In all versions hardness follows by the bijection and the standard gate-by-gate parsimonious reduction in [Vadhan, Lecture 13 §2.2, p. 4](https://people.seas.harvard.edu/~salil/cs221/spring14/spr10-lec13.pdf#page=4).

## D228b · A selector can avoid this hard event entirely

For fixed t and a the successful words, answers and halting times on all inputs are identical across X. In particular each table misses the empty conjunction, with the empty satisfying answer. For **every** assumed externally correct FP refuter R one fixed checked-first selector S returns that same miss on this entire family. Test the empty pair, return it when it verifies, otherwise call R. The positive branch never invokes R on these instances. This preserves T verification if supplied, by the checked fallback in L197b. A missed obligation would require an invalid returned pair or a family member on which fallback runs. A syntactically enforced validator rejecting the empty word does not require a promise about R.

Under P ≠ NP, for each fixed finite menu of FP procedures, even allowing polynomially many calls and explicit polynomial-time traces of any fixed FP R, there are arbitrarily large **satisfiable** X where none supplies an omitted activation on the constructed input. Otherwise run them all, check the outputs, and patch the finite exceptions to decide SAT. This also covers an algorithm with logarithmically many hint bits by enumeration. Thus any winning X225b disjunction procedure must sometimes take its **miss** branch even when the omitted event exists. This gives no counterexample to the disjunction, no consequence for a minimizer that avoids elementary misses, and no independence result.

**Comparison and next test.** [PI-163](../../proofs/alias196.md) hides SAT in semantic positivity under an observer, and [D87a](cycle87.md) treats smaller rival existence. Here every activation formula is a one-variable tautology and the hard predicate is solely the transition used. Compare [two-way automata nonemptiness, §7.2](https://research.cs.queensu.ca/TechReports/Reports/2019-637.pdf#page=24) for a different, unbounded question. The next test is whether the actual earlier-competitor search records in PI-170 exclude such hidden computation even after elementary misses are removed. Do not infer absence of activations from a failed search or use the promise to recover a seed from a selector's mandatory reply.

**Control.** Python 3 checks the blank-head probe, count, local availability and time for all two-variable truth tables. It does not check the entire compiler. Expected `D228 4096`.

```python
from itertools import product
checks=0
for mask in range(16):
    # y, x1, x2, five forced-zero dummies
    t=8
    z=list(product(range(2),repeat=t))
    C=[(0,1,2)]*mask.bit_count()+[(0,i) for i in (1,2)]+[(i,) for i in range(3,t)]
    n=24+9*t
    assert (n+1)*(2*len(C)+1)+2 <= (n+2)**2
    count=0
    for a in z:
        y,x,w,*d=a
        bad=y*((mask>>(2*x+w))&1)+(1-y)*(x+w)+sum(d)
        tape={bad:1}
        fired=tape.get(max(0,bad-1))==1
        count+=fired
        assert fired == ((not any(a)) or (y and not any(d) and not (mask>>(2*x+w))&1))
        checks+=1
    assert count-1 == 4-mask.bit_count()
    for c in C:
        for j in range(t):
            cells={}
            for a in z:
                if any(a[3:]):
                    key=tuple(a[i] for i in (*c,j))
                    cells[key]=cells.get(key,0)+1
            assert len(cells)==2**len(set(c)|{j}) and min(cells.values())>=2
print('D228',checks)
```
