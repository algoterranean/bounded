# X70 · Ordered tuples, larger checkpoints and short tournaments

Cycle 70. X for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex). Ordinary v1 and the stated theories. [L57](../L/cycle57.md), [E67a](../E/cycle67.md), [E50a](../E/cycle50.md), [G67](../G/cycle67.md), [D69](../D/cycle69.md). No complexity assumption in the collection arguments.

## X70a · Sharp order of the slack for repeated binary blocks

For every fixed integer C≥1 and h=ceil(log₂ U) there are polynomial-size AC⁰ maps on U positions returning r **increasing** positions in a marked set of size k whenever k≥r(1+h^(−C)). Take r≥1. Use nonuniformity. In particular for U-bit submissions at least 2r+ceil(2r/h^C) of whose entries are eligible, one can return r eligible entries of one color in this order. Conversely, for any fixed-depth polynomial-size AC⁰[2] family extracting r equal-colored entries even in arbitrary order for every coloring of 2r+g positions, one needs g+2≥r/log^D r eventually, for some fixed D. A violation of either direction refutes this claim. This is an obstruction to universal extraction. It gives no such lower bound on what a theory could infer for a more special prediction problem.

**Precision.** Improve E67a's relative error δ to h^(−C−1)/64. At each integer threshold t, thinning with inclusion probability 1−2^(−1/t) gives mean ≥1/2 for k≥t and ≤1/2−cδ for k≤(1−δ/2)t with absolute c>0. If necessary repeat a normalized amplification before E67a's final constant-gap construction. Namely AND b=ceil(10h) independent copies, OR ceil((ln 2)2^b) independent repetitions of this AND. Writing q for the original success probability, the new one is f(q)=1−(1−q^b)^ceil((ln 2)2^b). It satisfies f(1/2)≥1/2 and f(1/2)≤1/2+O(2^(−b)) by the logarithm expansion. On [1/2−1/(8b),1/2] the derivative is at least c' b with c'>0 independent of b, since q^(b−1)≥Ω(2^(−b)) and (1−q^b)^(ceil((ln 2)2^b)−1) is bounded below. By monotonicity a lower-side gap ε therefore becomes at least c'' min(bε,1)−O(2^(−b)). After C+1 fixed stages this gives a constant gap for all sufficiently large U. Each stage has polynomial cost. Apply E67a's two amplifications and final AND, fixing wires by the union bound, to obtain the simultaneous interval estimates. Bounded U can use tables.

Use E67a's splits on dyadic intervals. Each marked leaf has positive length and length at most

    k^(−1) ((1+δ)/(1−δ))^h < k^(−1)(1+h^(−C)).

Empty leaves have zero measure. Use grid points j/r for 0≤j<r and the left-closed right-open convention. A single leaf cannot contain two grid points. Its index is computable by the comparisons in E67a on polylogarithmic arguments. Select by parallel testing and check the answer. For the color version run both tests and take any legal result. If n is the ambient length, use U=n and mask out irrelevant submission ordinals. An eligible set need not be contiguous. For omitted positions s=n−u, a block of length B=s+2r+ceil(2r/h^C) has enough eligible entries in any legal distinct submission. This is a universal implication between the shallow guards. No arithmetic count on arbitrary subsets is required internally.

**Necessity.** Pigeonhole forces g≥−1. Take d=g+2 and t the largest odd integer with td≤2r+g. Repeat each of t bits d times and fill the rest with equal numbers of zeros and ones, possible by parity. The minority has at most r−1 positions. Thus any extractor, or just its reported color, computes exact majority of t bits. The same argument after hardwiring omitted positions applies when the total ambient width remains polynomial in r. With a larger ambient U the bound uses log U instead.

To see the degree cost without any uniformity assumption, approximate the resulting circuit over F₂ by pointwise probabilistic polynomials of degree at most log^A r for fixed A. An OR is the OR of O(log r) random linear tests on its inputs, except with inverse-polynomial error. Use independent choices and a union bound over gates at their true inputs. Parity is linear. One fixed polynomial agrees on at least 3/4 of the cube. For t=2p+1 use the [X57b](cycle57.md) basis of monomials of sizes ≤p optionally multiplied by majority. On the agreement set all functions then have degree at most p+log^A r, by replacing that majority. Dimension divided by 2^t is at most 1/2+O(log^A r/√t) by the central binomial estimate. Hence t=O(log^(2A) r), as required by the claim. In particular the exact threshold 2r−1 cannot be reached by a general shallow extractor. The lower bound already allows arbitrary nonuniform choice of circuits.

## X70b · One-length bootstrap

Keep L57's same Point device, and take increasing tuples of errors, including with omitted submissions. Write h=ceil(log₂ n), B as in X70a with U=n, and R=floor(n/B). Assume n is admissible and R≥1. Let H be any positive integer with the E50a compiler bound fitting n. For every fixed standard p≥0, in either of the two true universal expansions, the hypotheses imply Eval for every ordered circuit of length at most

    min(H, h R^p).

The negation requires a legal model with Point and the approximate collection property yet missing an evaluation in this range. This is local to n. No cofinal choice of devices is assumed.

The E50a test for H gates uses P=4H, K=3P and requires n/3 ≥14P+9P(P−1)/2 + K(14+4K)+2K+5. Thus H=floor(c√n) works with a sufficiently small positive standard c at large n. The initial length h is easy in the expansions. After substituting ordinary input bits for input gates, test all ≤2^h vectors in parallel and take the first valid one. This is a polynomial in n with a true universal shallow postcondition. To avoid any input width issue first normalize the used input fields by parallel read from the supplied input. Allow unused slots and default invalid shapes.

Given Eval through d≥1 and a circuit of length g≤min(H,dR), compile E50a for that circuit. Take its checkpoints at min(id,g), 1≤i≤ceil(g/d). Repeat each checkpoint B times in the n-row list, with dummies elsewhere. Use X70a on submission ordinals by matching their listed addresses to each checkpoint block. An incorrect recovered color would give r increasing errors on identical copies. One individual gate evaluation suffices even if the refutation requests an entire rectangle on these r copies, by copying this same evaluation. Thus a represented bitmap of all checkpoint truths exists. Add the known empty checkpoint.

Every true checkpoint gives one actual partial evaluation. Fix the values of the operands entering the next ≤d gates from outside the segment. Absorb them into the constant truth tables of those gates, ignoring unused pins. For a gate with no remaining operands use a constant. This is a bounded-number layout on the given witness. The ordered-gate convention of E50a permits all binary tables. If using a smaller basis, constants, copies and single-input restrictions of AND, OR, NOT also suffice. Apply Eval through d, then concatenate. Hence the next checkpoint is true. Induct on the obtained bit string alone. The last bit gives the requested evaluation. Repeat this implication **externally** p times, with d capped at H. No induction on a varying evaluation predicate is assumed.

In particular, for every fixed δ>0, if n/(s+r)≥n^δ at one large length then R≥n^(δ/2) eventually, and one fixed p suffices for Eval through H. This is a one-length strengthening of the cofinal converse. The cofinal equivalence with n/(s+r) dominating every internal number follows from the same argument by taking n large enough both for all checkpoint encodings and the required ratio. The reverse direction uses the exact bitmap under Cof and Eval, with s=0 and r=1. The local claim does not state an equivalence with full execution. Over bare V⁰ with no omissions the d→dR step separately holds with B=r² by L57a and starting d=1. The shallow advice argument of X70a does not apply in bare V⁰.

## X70c · PI-91 local batches

I pass the proposed extension of [G67](../G/cycle67.md) for fixed old-language shallow tests with arbitrary parameters, where each finite ground fragment has polynomial lengths and the new choice functions stay outside the old schemes. A batch has t entries with witness bound w, t(w+1)≤s. Output a truth bit per entry and one witness for each yes. For zero rows use a deterministic default. Consistency is on repeated **entire** arguments. No common choice is imposed on overlapping rows of two distinct batches.

For each fresh argument choose uniformly from all full legal batch replies. True negative entries use zero padding. Encode a positive witness as a (w+1)-bit marked string to allow shorter lengths. Using separate flags the full choice uses ≤2s bits plus logarithmic shape fields. If t,w vary with the caller, also guess t,w for nonempty legal batches and check them against the actual normalized query. They range through s. Encode an empty batch or malformed interface separately without guessing unbounded w. In a fresh batch guess the count c of true entries as an integer from 0 to s. For a fixed transcript, flag count is a constant and can be checked externally. Verify every flagged entry against the actual argument by the old shallow test. At the true c any passing vector must have exactly the true flags, since a false positive cannot verify and omitting any positive would leave fewer than c. No negative test is needed. Every witness tuple has one canonical encoding.

Apply a single fresh isolation hash to this entire tuple. Over uniform hashes and dimension from 1 through the fixed bit width plus one, every particular legal tuple out of K is the unique survivor with probability at least 1/(8K) divided by that dimension range. Repeats use their original replies. The conditional probability multiplies in the actual adaptive query order. For fixed guessed counts and hashes on an isolated true path there is precisely one accepting transcript test on that input. At a first hypothetical disagreement the argument is unchanged and the true count forces the right flags, then the hash pins the tuple. Repeats, malformed arguments and empty batches are forced by their checks. Thus summing over guesses and absorbing the isolation losses costs O(J log(s+2)) bits for J batch calls with fixed shape conventions. For a witness matrix with more components, charge its complete canonical field width including auxiliary length tags.

For fixed transcript bits and polynomial-length parameters the tests are shallow in the raw data because all earlier replies are already guessed. To handle exponentially many transcript tests amplify each constant-error probabilistic polynomial by exact majority of O(J(s+1)+1) independent copies. This gives pointwise error below one sixteenth divided by the number of transcript candidates at degree O((J(s+1)+1)polylog n). On every isolated input the union bound over all tests is then valid. The polynomial sum for a product in G67b pays this degree only once. This argument fails if "arbitrary parameters" permits calling a deep new operation on variable data as a unit-cost verifier, or if the proof imposes independent per-row choices but later requires equality of those choices across distinct batches. Under the stated interface, returning whole witnesses gives the two directions needed for the generated-domain truth equivalence. Every represented witness verifies in the finite checks, and every true positive on the actual path is accompanied by a represented witness.

## X70d · Audit of PI-90 and the single-list improvement

I pass [D69a,b](../D/cycle69.md) and [A69a–c](../A/cycle69.md).

* Failure of PB gives arbitrarily large failing windows for every exponent. Finite small exceptions could be absorbed unless an actually perfect table exists, which may be padded. The choice b_i=m_i^(2i) gives n^C≤m_i^(2Ci²) even at the far endpoint. Consequently the stated d=4i²+3 in D69a controls the full interval **only for C≤2**. For arbitrary fixed C choose d_i=4i³+3 instead. This keeps all other estimates. The choice must support the outermost compilation exponent too. With that correction the same S works eventually for each fixed predicate, scale and hint bound.
* The symmetric referee uses a genuine verification of the opponent's proposed miss, with a word-length guard in addition to its pair bound. A strong first hint wins by escaping any real miss, a strong second hint exposes every bad first hint and otherwise leaves a good one. This includes dummy or invalid hints because the empty formula provides a miss on invalid programs. For an output bit, competing zero and one winners cannot coexist at their intersection.
* In A69a let L,K,D,t,T be its parameters. For a column intersection of density at least 1/L each sampler hits with probability ≥1/(8L). The pairwise group has expected hit count ≥16L and variance no larger than the mean. The missed-set projection on both ends of a walk operator has norm at most its density plus the nonconstant operator norm. The first and last vectors multiply to density. The missed positions need not be consecutive. At empirical fraction ≤1/D at most TK(b+1)/D=T/4 groups hit. Union over position subsets and 2^(wt) intersections fits the stated probability. For a minimizing j-tuple in the nonsparse branch, each additional column leaves ≥a_(j+1)≥a_j/2 successes. Multiplicity is needed here. The sample is known when the optimization queries are asked. In the smaller-questions variant a single column costs only w guessed bits and O((w+1)(1+b/log L)) total expected coins still suffice. Restarts use independent coins.
* For A69b the hit list contains columns rather than verified assignments. Testing whether each has any winning row and then isolating a row works on that fixed list. If none exists for a listed column, the compiled word can be negative. PB removes that alternative on its own budget, but the separate wide retrieval still costs a witness of that budget.
* For A69c use G_B, G_H, G_H' for correctness on every word through the three increasing word horizons. The G_H' table rules out a hitting list by furnishing an all-winning row. On the same table as column a winning row in the cover must be G_H. Test every candidate in this one cover against every challenger there at budget B. The G_H member survives and defeats every candidate outside G_B. Use any survivor to evaluate bounded prefix-extension questions on every earlier valuation, with B chosen after compiling the fixed search predicate. This gives genuine shortlex minimality, independent of the coins. The concentration estimate holds after the repair to d_i above. Correctness on the promised intervals has probability one. There is no such demand elsewhere.
* Under P≠NP the independent hard intervals of D69b work with exponent i held fixed during each contradiction. Hence simulating all lengths through s^(3i), algorithms through i and hints through i floor(log n) is polynomial at that stage. Choosing arbitrarily late source lengths then handles every fixed algorithm eventually. The hard set is not asserted decidable.

**Controls.** From atg run `python3 -B verify.py --lean` for inherited controls. This Python 3.10+ test prints forced 44240 and cover 104960. The checks concern the repetition reduction and abstract one-list filtering only.

```python
from itertools import product
count = 0
for r in range(1,9):
    for g in range(-1,r+1):
        n = 2*r+g
        d = g+2
        t = n//d
        t -= 1-(t%2)
        for x in product(range(2),repeat=t):
            ones = d*sum(x)+(n-d*t)//2
            assert (ones>=r)==(sum(x)>t//2)
            assert (n-ones>=r)==(sum(x)<=t//2)
            count += 1
print('forced',count)
cnt=0
for scores in product(range(4), repeat=3):
    if 3 not in scores: continue
    for f in product((0,1),repeat=9):
        def hit(i,j,s):
            return scores[i]<s and (scores[j]>=s+1 or f[3*i+j])
        for mask in range(1,8):
            A=[i for i in range(3) if mask>>i&1]
            if all(any(not hit(i,j,2) for i in A) for j in range(3)):
                B=[i for i in A if not any(hit(i,j,1) for j in A)]
                assert B and all(scores[i]>=1 for i in B)
                cnt+=1
print('cover',cnt)
```

**Next test.** Seek a bootstrap with a growing internal number of rounds without using induction on the existence of a gate vector. The proof of X70b supplies each fixed number of rounds separately. The strong-table tests above leave both the ordinary uniform selector question and the truth of PB open.
