# E50 · Aggregate SAT bits on prefixes extract an ordered evaluation

Cycle 50, E with PI. Revision 1 for independent review. Use [L22](../L/cycle22.md) marked raw words and original v1 unary syntax. The construction is internal to bare V⁰ and thereby to T₀. No complexity hypothesis or execution principle is assumed. Use [the contract](../../baseline/Track_A/WORK_ORDERS.md).

## E50a · Exact list compiler

For every internally given valid topologically ordered Boolean gate array H of length h, with the externally supplied input assignment X as a string parameter, and every integer n divisible by three satisfying the bound below, V⁰ proves existence of a single rectangular list of h+1 marked formulas F_t of raw length n, t from 0 through h. Write P(t,V) for a marked t-bit assignment respecting gates 0 through t−1. Then for each such t,

    ∃b A(F_t,b)    iff    ∃V P(t,V).

Both directions have explicit bounded-comprehension maps given the indicated witness. In particular an assignment at t<h supplies one at t+1. No statement here asserts existence of a string coding all prefix witnesses. All clauses have width ≤3 and every variable occurs at most three times. Thus A may also be the restricted verifier with any fixed width and occurrence caps both at least three. A counterexample would require a valid H,X and permitted n with no such list or a failure of a witness map at a particular prefix.

**Gate conventions.** Use one-hot input and predecessor indices in polynomial rectangular fields, a finite gate alphabet with fan-in ≤2, constants, and read-only input bits. Gate types AND, OR, NOT, COPY suffice. Allow any of the sixteen binary truth tables. For every active k<t let u,v be its operand indices. Replace missing operands by k and let its truth table ignore them. For input and constant gates both operands are k, and the result is the given bit. This uses only local bounded queries to X and H. For every inactive k≥t set u=v=k and use projection onto the first operand. This last operation imposes no condition on gate k. All indices used as sources are thus <h, and every nonignored operand of an active gate is earlier.

**Fixed physical names.** Let P=4h, K=3P. For each gate k and bits a,b use a triple in position j=4k+2a+b, 0≤j<P. Its three literal names are the *physical* indices 3j+1,3j+2,3j+3, each occurring only once in this first portion. Their semantic labels are u,v,k. Use signs forbidding exactly the tuple (a,b,1−f_k(a,b)), where f_k is the chosen active or inactive truth table. A literal forbidding zero is positive, a literal forbidding one is negative. Thus were all copies of each semantic label equal, the four clauses would express precisely the gate relation, including when the operands coincide.

**Enforcing equality without prefix sums.** Write λ(i) for the semantic label of physical name i. Let π(i) be the least larger index of the same label if one exists, otherwise the first index with this label. This is bounded minimization on 1,…,K. It has a bounded inverse by taking the preceding equal label, wrapping from first to last. For each i in this order append a pair of binary implications in clause notation,

    ¬x_i ∨ x_{π(i)},             ¬x_{D(i)} ∨ x_{D(π(i))},
    D(i)=2K+1−i.

The second implication is on dummy names in K+1,…,2K. The two clauses have constant **combined** token length 14+4K, since each binary clause occupies 6 plus the sum of its indices. Their separating boundary uses only i and π(i). Each real name occurs in its one gate clause, once as antecedent and once as consequent. Each dummy occurs just twice. Dummy assignments may all be zero.

Agreement of the real copies is provable even on nonstandard classes of indices. If any slot of a label is true, take the greatest true slot of that label. Its successor must also be true, hence it wraps to the first. If any slot of that label is false, take the least false one. It cannot be first and its previous slot is true, contradicting the corresponding implication. All minima, maxima and predecessor arguments here use bounded-number formulas on supplied strings.

### Address calculation

Count token offsets from zero. Each triple j has length 14+9j, hence starts at offset 14j+9j(j−1)/2, using zero for the product at j=0. Use the doubled equality to define the integer offset. The product of consecutive numbers is even by the usual bounded division by two, and the increment formula follows by expansion. Let U=14P+9P(P−1)/2. Pair i starts at U+(i−1)(14+4K). Thus the body occupies

    B=U+K(14+4K)

tokens. Take any n=3N with N≥B+2K+5. Set g=N−B. Append one positive unit clause with g−4 strokes, using a name greater than 2K. Its total length is g. The new name occurs once and is the exact greatest index, including when h=0. Unused indices in the gap may be assigned zero.

Use tokens 000 open, 001 close, 010 positive, 011 negative, 100 stroke, 101 literal end. Each clause of width d with given literal indices i_l has internal literal starts at offsets 1+∑_{q<l}(i_q+2) from its open token, with at most two summands. Each token and each constituent bit is obtained by bounded tests of these offsets. For an arbitrary raw position one may quantify the enclosing clause number and use comparisons to the two endpoints. The formulas partition the output since consecutive offsets meet and the displayed last offset reaches N. All arithmetic is addition, multiplication, bounded division by fixed small integers and comparisons. No bit oracle for arbitrary numbers or data-dependent rank is used.

Take a fixed rectangular stride n+1 for the formula bits and a terminal one per row. One application of bounded comprehension over (h+1)(n+1) positions supplies the entire list. If another marked array convention is required append its outer marker, using the same fixed offsets. Every query is shallow under polynomial budgets, even though n is an independent input parameter. The order bound N=Ω(h²) is sufficient with the explicit displayed constant. A large n need not be polynomial in h alone.

### Witnesses and the single-step extension

Given P(t,V), extend the t supplied gate bits by zero for inactive gates. Assign x_i for i≤K its semantic bit, all dummies and unused positions zero, then the final fresh unit one. Supply the exact length g−4 and the marker. This satisfies every triple and implication, by the gate relation and the inactive projection. Conversely pick the first output copy for each gate, for example name 12k+3. Agreement of the copies and the four clauses show that restricting these bits to k<t is a valid t-bit evaluation. Both constructions are bounded comprehension with given parameters.

The empty prefix exists outright. Given a solution at t<h, project its t values and append exactly the local truth value of gate t on its already supplied operands or input bit. Use bounded comprehension to produce that one new string, then encode at prefix t+1. The physical equality cycles may change but are recomputed directly. This construction is conditional on the single earlier witness and invokes no induction with a string quantifier.

## E50b · Sharp distinction between pointwise and joint answers

For each valid H,X let the aggregate condition ask for **some** admissible n as above and a single marked string Y with h+1 bits satisfying, for all t≤h,

    Y(t)=1    iff    ∃b A(F_t,b).

Over V⁰ this condition is equivalent to existence of the full gate evaluation of this H,X. Indeed Y(0) is one, and Y(t) implies Y(t+1) using the previous maps. Apply bounded-number induction to Y(t) alone, or take its first zero. Then Y(h)=1 yields the full evaluation. In reverse, a full evaluation restricts by comprehension at any t, so the all-ones vector works for **every** admissible n. This proves an equivalence for the transformed lists. A proof relying on unguarded induction on “there exists a prefix witness” would fail in bare V⁰.

Universal closure of the aggregate condition therefore gives the full ordered circuit value principle. In particular it supplies MCVP by unrolling a layered monotone array in layer-major order with predecessor positions given by a layer offset and a within-layer index. By [Cook and Nguyen, Theorem 8.44, proof on PDF p. 200](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=200) this reaches TV⁰; conversely its bounded bit recursion evaluates the ordered array by a single step formula reading the previous gate bits. See also [Z28](../Z/cycle28.md). This is a two-sorted conclusion with its specified translation.

If a model merely has cofinally many pointwise correct devices, the length bound can always be met for any H. Obtaining Y is the extra requirement. An internally available array of evaluations of the device on the compiled list suffices by output projection and its pointwise correctness. Existence of an evaluation separately for each row supplies no such array by bounded comprehension alone. In any model lacking evaluation for an H, every one of these lists at the indicated n lacks an internally exact joint answer vector. No standard SAT decision algorithm or strengthened machine clock is supplied. A possible falsifier is a model containing that vector for such an H without its full evaluation.

## E50c · Width two for deterministic paths

A related aggregate equivalence reaches the deterministic path axiom with width two and occurrence cap three. Fix k≥1 states, d layers of total one-successor maps f_i on these states given as one-hot arrays, and a start s. For every t≤d use semantic variables x(i,u) for 0≤i≤d and u<k. Require the initial x(0,s) by a binary clause with two copies of that literal. For each i<d and u require x(i,u) → x(i+1,f_i(u)) when i<t, using x(i,u) → x(i,u) otherwise. At each layer forbid every pair of distinct states simultaneously by two negative literals. Use k² slots including the diagonal, replacing diagonal clauses by tautologies on the same state.

The number of binary clauses is P=1+dk+(d+1)k². Allocate fresh physical names 2j+1,2j+2 in slot j, K=2P. The descriptor offset is 9j+2j(j−1), since each binary slot has 9+4j tokens. Layer, state and pair indices use fixed rectangular offsets. The same paired implications follow starting at 9P+2P(P−1); their costs and multiplicities are unchanged. Use the same fresh unit padding rule. Every semantic variable has an occurrence by its diagonal slot.

A supplied path gives the one-hot rows through t and empty rows afterward. Conversely an assignment gives at most one state per row, with existence through t by bounded induction on the assigned bits and totality of each map. Thus one can project the path and extend it one step by the unique indicated successor. The argument with the aggregate prefix vector now gives the full path, and a full path implies an all-ones aggregate vector. This uses no general ordered-gate reduction to width two. Restricting the maps to a single repeated total map and d≤k gives the usual bounded functional path principle as a special case. Occurrence cap two remains outside this construction.

## Controls

Run python3 -B verify.py --lean for inherited tests. This diagnostic checks all sixteen binary functions, all three prefixes and all full truth assignments for a pair of gates with repeated operands. It prints 192. The incidence and padding calculation is analytical.

```python
from itertools import product
count=0
for g in product(range(2),repeat=4):
    for m in range(3):
        gates=[(0,0,[1]*4),(0,0,g)]
        desc=[]
        for k,(i,j,t) in enumerate(gates):
            if k>=m:i,j,t=k,k,[0,0,1,1]
            for a,b in product(range(2),repeat=2):
                desc += [(i,a),(j,b),(k,1-t[2*a+b])]
        K=len(desc)
        nxt=[]
        for i,(v,_) in enumerate(desc):
            nxt.append(next(1+(i+d)%K for d in range(1,K+1)
                            if desc[(i+d)%K][0]==v))
        assert sorted(nxt)==list(range(1,K+1))
        assert all(12+i+j+2*(2*K+1)-i-j==14+4*K
                   for i,j in enumerate(nxt,1))
        for x in product(range(2),repeat=2):
            ok=all(any(x[v]!=bit for v,bit in desc[s:s+3])
                   for s in range(0,K,3))
            assert ok==all(x[k]==t[2*x[i]+x[j]]
                           for k,(i,j,t) in enumerate(gates[:m]))
            count+=1
print(count)
```
