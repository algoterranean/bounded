# A73 · Clock dialogues and deterministic tally truths

A, Cycle 73. Proposed for PI and L or X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex) §§01–02, 57, 118–121, [Z32a](../Z/cycle32.md), [L72](../L/cycle72.md). No complexity premise. A73a,b explicitly quantify the exponent. A73c returns to the original fixed quadratic clock. No advice or uncharged input access.

## A73a · Exact number of attempts in the true universal base

Write M=|e|+|k|+2 for the combined binary lengths plus two, k≥1. Use the PI's sentence L* with variables e,k,y,c. In

    A(e,k,y,c) = G(y) ∧ (|c| ≠ (|F|+2)^k ∨ ¬S(e,F,c)),

G is the marked ordinary good-pair test for y=(F,a), S is verified success with |c| updates including the last, and c is a number of the specified binary length. Invalid e rejects. Define the length test by saturated powering with cap |c|+1. Thus A is open in the universal FP language. L* asks ∀e ∀k≥1 ∃y ∀c A.

For every fixed r≥1, the following are equivalent.

1. There are r FP terms t_i(e,k,c₁,…,c_{i−1}) such that the universal closure of the disjunction of A(e,k,t_i,c_i) for 1≤i≤r at k≥1 is true.
2. One deterministic multitape algorithm given e,k prints a good pair missed by e at exponent k in time at most M^(C k^(r−1)) for some fixed positive integer C.

A counterexample would give a mismatch for some r. By the [KPT theorem as stated by Oliveira, Theorem 3.2](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/Oli25-Survey.pdf#page=6), provability of L* in U, the true universal FP base, gives 1 for some r. Conversely the disjunction in 1 belongs to U and implies L* by logic, successively taking a defeating clock at each attempted y if all y lose. Taking some r is therefore equivalent to one joint selector in time M^((k+1)^d) for some fixed d. To absorb C choose d≥r−1+ceil(log₂ C). Conversely (k+1)^d≤2^d k^d. This passes PI-96 and supplies the exact attempt count for a given power of k up to a constant factor in the exponent.

**From terms to printing.** At the first r−1 attempts, substitute earlier clock values, compute y, and on a malformed y pass 0 as c. Otherwise construct the exact clock numeral with one leading one and all remaining bits zero. Check S. Return a valid failure immediately. If none has appeared, emit the last term **unchecked**. All earlier disjuncts are false on this history, so the last one is true for every c, including an exact clock. If r=1 no checking is required.

For current input length N≥M including earlier buffers, the next pair costs N^O(1). Exact clock construction, verification, total stored history and simulation then cost N^O(k), including malformed branches. Use a common constant for the fixed finite set of terms. After i checked attempts the bound is M^(C_i k^i) by composition. Printing the last answer only raises the last bound by a constant power. Verifying the last pair as well would add an unnecessary k.

**From printing to terms.** On the first r−1 attempts emit the marked satisfying assignment and word made of at least N copies of a fixed tautology, where N is the current total length as above. The word has length ≥N and can be written in linear size at constant unit cost. If every previous disjunct is false, each corresponding c has exactly the required length. Hence current total length grows to at least N^k at each such step, regardless of clock bits. By the last attempt N≥M^(k^(r−1)). Run the printer on e,k for at most N^C of its steps and return its output, with a default on timeout. This is FP on every history, including malformed histories, and it succeeds whenever all earlier disjuncts are false. No verification of the printer's semantic guarantee is supplied to bare PV₁. There one needs a proof of a suitable universal disjunction.

## A73b · Parallel portfolios

Allow each of r FP stages to propose an explicit nonempty list of y, with one independent clock answer per entry. The next stage reads the entire tuple, encoded with lengths and linear overhead. Winning means some proposed y passes A against its actual clock answer. For every fixed r this is equivalent to printing a list containing a correct failure in time M^(C k^(r−1)) for some C. Simulate each earlier batch exactly as above and return the final list without checking it. The cost of even polynomially many exact clocks is still N^O(k) because their count is polynomial in N. Conversely the padding stages need only one entry each. Use the list algorithm at the end. This is an external statement about legal tuple histories, requiring no assertion that arbitrary malformed tuple codes supply all missing replies.

A list guarantee yields a single printer in time M^O(k^r) by direct verification, hence a single-answer dialogue of at most r+1 attempts. A strict gap is not claimed. At fixed k all these costs are polynomial in |e|. This observation removes list width as an obstacle to ordinary fixed-clock selection when even one correct explicit pair is included. It supplies no algorithm to obtain that list in the first place.

## A73c · Exact strength of uniform extended Frege generation for the catalogue

Use the L72b proof-independent enumeration and B_d, C_{d,m} for the fixed quadratic lower bound. Take ePK with distinct fresh extension variables, quantifier-free conclusions, and the marked tape convention in L72b. Let TT consist of all standardly true unary deterministic acceptance assertions

    ∀n ∀T [Tape_P(n,T) → Accept_P(n,T)].

Here n is a two-sorted number, T a string, and P a fixed polynomially clocked bit recursion on n alone, with bounded-number tape test and output. The width is polynomial in n+2. No arbitrary input string enters the computation. T merely exhibits the unique deterministic computation, whose existence and uniqueness V¹ proves. Include any finite number of tracks via a single concatenated tape with offsets. Write TTᵇ for the [Z32a](../Z/cycle32.md) translations. This is different from the true tally NP existence axioms in [L68](../L/cycle68.md).

**Claim.** The following are equivalent.

* PV₁ + TTᵇ proves L₂.
* V¹ + TT proves L⁺.
* For some fixed d, C_{d,m} has ePK proofs generated in polynomial time on unary m for every m.

A falsifier would separate any two criteria. This proposed strengthening of L72b concerns the intermediate theory with explicit tally premises. We do not infer a proof in bare PV₁ from an externally correct generator. The first equivalence follows from Z32a for pure universal closures. The rest uses the following argument.

### Remove finitely many unary premises from the translation

Discharge the finitely many TT assertions used in a proof of L⁺. On free E, V¹ proves existence of Y,Z or a counterexample n_j,T_j to one assertion. More precisely put all alternatives' data out front, encode each n_j as the length of an existential string and use a disjunction with the full failure test H(E,Y,Z) and one bad-tape test per j. Empty dummies are allowed. The remaining matrix has bounded-number quantifiers only. By [Cook–Nguyen, Theorem 8.13](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=190), obtain VPV terms in E witnessing this disjunction. In particular a common fixed polynomial p(m+2) bounds the values of all n_j for m=|E|, provably by term bounds. The terms for Y,Z depend only on E.

Supply a **free** marked rectangle R of the deterministic tapes of all used P at every n≤p(m+2). Require their individual tape tests and acceptance, with zero padding and fixed polynomial row widths. Let Q(m,R) check this by bounded-number quantifiers. Uniqueness of each tape holds by induction on its position. Thus Q implies that every bad-tape alternative is impossible, even when the index n_j depends on E. The fixed Y,Z terms must work. Capture their graphs in the catalogue by [Lemma 8.39, equations (8.11)–(8.12)](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=197), as in L72b. Pick a fixed d including that candidate. Obtain in V¹ the bounded-number theorem on free inputs

    (m=|E| ∧ Q(m,R)) → B_d(E,tapes).

The candidate itself is independent of R. The antecedent is needed only in verifying success. All false guesses for either candidate tape make its catalogue implication true. Unique graphs and length bounds suffice, so the argument can be performed in V¹ with conservative VPV definitions and then returned to the old language.

Apply [Theorems 7.51](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=183) and [7.48](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=179) at numerical parameter m and all indicated string lengths, using precisely the fixed translation of L72b. This gives uniform ePK proofs of the implications. At each standard m, compute R by deterministic simulation of all P and all indices in range. Substitute its actual bits for R in the proofs after renaming extension variables disjointly. Substituting constants into PK lines and extension definitions preserves correctness, with identity on constants supplied by constant-size derivations if necessary. The translated antecedent is now a true constant expression, since |E|=m is fixed in the translation. Its PK proof follows bottom up by evaluation. Weakening and cut give the requested ePK proof. Remove any unused ordinary variables outside the conclusion by constant substitution. Every width, sum of simulation times, translated formula and generated proof has size polynomial in m+2 for this fixed derivation. All data are recomputed on unary m alone.

### Add one unary premise for the reverse direction

Given a generator, fix a polynomial clock covering it on all unary inputs, increasing constants for small lengths. Let P compute the generator output, form C_{d,m} from m alone and check the ePK derivation including the exact conclusion. Use the actual fixed bit-recursion implementations of these deterministic operations, with a default on malformed input and timeout. This supplies one true TT premise. V¹ has the tapes for all m. Hence the theory internally has such a checked proof at m=|E|.

For clarity, the verification-to-truth step uses two specific properties. The syntax in [Cook–Nguyen, Definitions 7.46–47](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=178) consists of a PK derivation from ordered extension definitions. Given an assignment of the original bits, evaluate extension variables in order. At each step the right side uses only earlier extensions and original bits. Other auxiliary variables can be set to zero. Evaluate the syntax trees of all formula occurrences on the extended assignment, using an ordered gate vector. Each Boolean operation is local. Equality of values for identical subformulas follows by induction on the explicit subtree length. A line with true antecedents and false succedents would violate an initial sequent or give a previous such line by its indicated PK rule, including cut by testing its cut bit. Bounded-number induction on the line order excludes this. These vectors have polynomial length in the supplied proof and are available by bit recursion in V¹. This proves the required soundness for an arbitrary assignment, without hypothesizing that the generator always works in bare V¹.

Second, for fixed B_d the translation in [§7.2.1](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=162) is internally adequate. Implement it by the fixed syntax tree, expanding bounded-number quantifiers over their explicit ranges with guards. At atomic positions use the bit and last-one conventions on marked fields. At each connective the evaluation gate computes that connective. At each bounded quantifier the list of values has the advertised polynomial bound and the big disjunction or conjunction evaluates it, by induction on its range. This finite induction on syntax gives correctness on all represented arguments, including at nonstandard widths. The checker may use this very translation routine in its TT definition. Thus B_d holds on the actual marked tapes, which V¹ supplies for every one of the fixed finitely many candidates. Hence some H holds and L⁺ follows.

**Boundary.** Failure of uniform ePK generation for all d would already establish nonproof even with these true deterministic tally axioms. If one prefix has all tautologies but this holds, it expresses a proof-generation obstruction distinct from a mere failed standard selector. No separation among the three levels, namely bare provability, provability with TTᵇ, and existence of an FP selector, is claimed. The same method does not eliminate an assertion with a free arbitrary program input inside the unary check. Its independent substitution is the decisive feature.

## Control and next decision

This checks growth for the padding stages and masking of two data-dependent bad indices by a common rectangle on small inputs. It does not certify any formal transfer.

```python
from itertools import product
checks=0
for M in range(3,10):
    for k in range(1,6):
        for r in range(1,5):
            N=M
            for j in range(r-1):
                N+=(N+2)**k
                assert N>=M**(k**(j+1))
            assert N**3>=M**(3*k**(r-1))
            checks+=1
for truth in product((0,1),repeat=3):
    for good in product((0,1),repeat=2):
        for tape in product((0,1),repeat=3):
            Q=all(a==b and b for a,b in zip(tape,truth))
            for i,j in product(range(3),repeat=2):
                bad=not truth[i] or not truth[j]
                if bad or any(good):
                    assert not Q or any(good)
                checks+=1
print("A73",checks)
```

Expect A73 2444 on Python 3. For the package run python3 -B verify.py --lean from atg. Highest priority for review is the free rectangle argument and its converse at all nonstandard m. Next test whether truth of a deterministic generator for this specific catalogue admits verification without invoking the unary premise. This requires an actual proof transformation or obstruction. The standard truth of the premise alone is insufficient.
