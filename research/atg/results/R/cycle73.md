# R73 · Coding actual SAT replies using the remaining incidence budget

R, Cycle 73. Proposed proofs for PI and D or X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex) §§01, 117, 127, 138. Dependencies [R12a](cycle12.md), [R40](cycle40.md), [R44](cycle44.md), [R57a](cycle57.md), [R67](cycle67.md). No complexity separation is needed. R73a,b keep the ordinary v1 deadline. R73c treats a different question with a variable exponent.

## R73a · A short record for an arbitrary supplied answer

Let F be a positive v1 word of n bits. Fix its first r distinct names in increasing order to their bits in **any** supplied satisfying assignment, taking all names if fewer occur. After deleting satisfied clauses and false fixed literals, at most

    L = floor(n/(3(r+1)))

literal occurrences remain. Each surviving literal originally contained at least r+1 unary tokens. With all names fixed there is nothing more to encode.

The following deterministic polynomial-time encoder and decoder work for every such pair and r≤n. They use the prefix bits followed by at most

    ceil((15d+h)/16) ≤ ceil(√(19n/96))

additional bits. Here d is the remaining number of names after the reductions below and h the number among those d occurring at least four times. Decoding need only return some verifying answer for F, possibly different from the supplied answer. This is important because erasing valid but irrelevant choices can change the original named projection. A violation would require a positive pair on which the construction fails the indicated length, verification or cost bound.

**Reduction.** Deduplicate each clause and erase tautologies. Repeatedly eliminate any pure name by setting the corresponding literal true, and any name occurring exactly twice with opposite signs by replacing its two clauses (x∨A),(¬x∨B) with A∨B. Use deterministic tie breaking by name and clause order. Drop tautological resolvents and duplicate literals within clauses. This is the elementary one-by-one case of [Biere, Järvisalo and Kiesl, bounded variable elimination, pp. 11–12](https://fmv.jku.at/papers/BiereJarvisaloKiesl-SAT-Handbook-2021-Preprocessing-Chapter-Manuscript.pdf#page=11). Other names' occurrence counts never increase. The projected supplied answer still solves the remainder. Conversely an answer solving A∨B permits setting x to satisfy the two parents, since A and B cannot both be false. Undo the substitutions in reverse, setting values for disappearing free names arbitrarily before using them. No renamed output or shortened answer is allowed.

Every remaining name occurs at least three times. Of these d names, h occur at least once more. Charge the original unary lengths, retaining each occurrence at most once. Distinct positive indices, even ignoring r, give

    n ≥ (9/2)d(d+1) + (3/2)h(h+1).

**Encoding.** Send the h bits on the higher degree names. The remaining names have degree at most three. While a clause of width b≤3 remains, take the first such clause in a fixed order and specify the satisfying pattern of its b currently unassigned variables. Use lexicographic order on these 2^b−1 possibilities. Set all b variables and simplify. An empty clause causes rejection of a trial, and cannot occur on the supplied path. The variables assigned at different branch steps are disjoint.

Once every surviving clause has width ≥4, the incidence graph has a matching covering all these clauses. Any a clauses touch at least 4a/3 distinct names by the degree cap. Match each clause to a different name and set the matching literal true. Set remaining unused variables to zero and reverse the reductions. The graph and choices are computed from F and the earlier bits alone.

For b=1,2,3 we have (2^b−1)^16≤2^(15b). A single fraction in [0,1) selects successive patterns by repeated multiplication by 2^b−1, taking the integer part as index and retaining the fractional part. On the supplied path the half-open interval of compatible fractions has length at least 2^(−15(d−h)/16). It therefore contains a dyadic point with denominator 2^B for any integer B≥ceil(15(d−h)/16). Compute the first such point by multiplying the lower endpoint by 2^B and rounding up. The decoder needs no branch counts or separate delimiters. It knows h and the available record length. Finally

    ((15d+h)/16)² ≤ ((15/16)²·2/9+(1/16)²·2/3)n = 19n/96.

**Time on fixed multitapes.** With B fraction bits, the decoder takes

    O((n+L²+(B+1)(L+1)) polylog(n+B+2)).

One initial sort and sequence of joins on binary name records sets the prefix, keeping n-bit cost up to polylogarithms. Strip already satisfied clauses. Every further residual has O(L) literal and nonempty clause records. Repeated scans, radix sorts and joins implement one elimination or simplification in O((L+1) polylog(n+2)) time. Push reconstruction records to a stack, at most O(L) records per step. Reverse one substitution by a sorted join with the current assignment. Keep the large prefix and gap data separate until final output. Fraction updates cost O(B+1) per branch.

For matching, from a single unmatched clause grow the alternating search by scanning all edges from reached clauses and adjoining the owners of reached names. If there is no free name, at least 4/3 times as many clauses have now been reached. So within O(log(L+2)) layers a free name occurs. Maintain first predecessors and alternate along the resulting short path. Each layer or recovery step is a bounded number of sorted joins. At most L augmentations suffice. This proves the bound on tape without a random-access assumption. The exact original maximum index is kept for final emission, including any unused gaps. A trial verifies its answer. Bad records may be rejected or truncated within the same bounds.

## R73b · Replace the overflow condition on actual calls

Keep R67b's quantifiers, constants d₀≥2 and C≥1 for the mixed test, rational 0<λ≤1 and the same table family with sufficiently large fixed slack parameters. Write m for the q-state native code length, U for its largest scale and M=2^U. For every deterministic FP responder and all sufficiently large q the experiment obtains with probability at least 1−2^(−m)

1. An actual miss or invalid reply.
2. A residual overflow as specified below.
3. A nonzero square or the R67b mixed space at an active scale on the new **computed records of actual replies**, with all the same dimensions and weight guarantees.

In particular any residual overflow has n>5M² for all sufficiently large q. On much longer words an instance with a small residual core can also never cause overflow. Negation requires a responder evading all outcomes too often or a violation of the claimed accounting. This strengthens the overflow test while changing the measured projection on some replies. It does not strengthen a promise imposed solely on the raw named bits.

Keep the standard R67 projection whenever it has an acceptable trial given its own projected bits, including the chosen auxiliary decoder on every extra message. This is externally testable in polynomial time for fixed responders. Otherwise there are more than M distinct names and n>M², so the selected scale is U. Take r=ceil(M/U). Obtain d and h after substituting the first r bits supplied by the responder as in R73a. If

    r + ceil((15d+h)/16) ≤ M,

use the first r supplied bits followed by the h bits and the compatible dyadic fraction using exactly M−r−h bits. Use this M-bit record to define all shorter projections by truncation. If the inequality fails declare a residual overflow. Thus all actual records are computed before investigating any slopes. If n≤5M² then √(19n/96)≤√(95/96) M, and r=o(M), completing the endpoint proof. For any fixed c<96/19 the same proof reaches n≤c M² eventually.

**Charging the additional trial.** At scale U on n>M² add a flag for R73a decoding. Try this mode on every indexed R67a offset, with no extra message bits beyond the flag. Here B≤M, L≤nU/(3M), so the cost T per trial including the original seed generator is O((n+n²/M²) polylog(n+2)). The reset and verification inequality from R12a is defeated because the number of message choices for this flag is at most

    O(M 2^(k_U) poly(U+2)) ≤ O(M²/(U+2)^(A−c₀))

for a fixed c₀ and arbitrarily large fixed A as in R67b. At every verified failure of a fixed FP responder we have log(n+2)=O(U) when n>M², and log(n+2)≥2U. Constants can depend on the responder exponent, while the log powers are fixed by the decoder. Hence, taking A sufficiently large, the product of the message count with (s+1)²(n+T)log₂(n+T+2) is o(n²/(log n log log n)). R12a rules out any message generating an acceptable answer at the selected scale. The old trials retain their own costs. The new flag requires no extra private payload. In particular it never enumerates the 2^M possible records. It tests only the offset shifts actually generated on a native call.

Apply the original R67b slope and kernel procedure to the new records. A matched shift on the selected scale would decode an answer, which suffices regardless of any mismatch on erased bits. Independence in the cube argument concerns the random auxiliary inputs and the designated predictors omitting blocks. The labels can be arbitrary deterministic functions of the input payloads, including their decoder choice. The R67b union bound, O(m²) actual calls and external polynomial verification therefore apply unchanged. This carries no assertion that raw-label mixed ranks and compressed-label mixed ranks are equal.

## R73c · Independent variable-exponent replay check

Consider binary k with native deadline (n+2)^k. There is a single valid fixed program U₀ such that every fixed deterministic multitape emitter on (U₀,k) which produces a witnessed failure at arbitrarily large k requires, at each sufficiently large such k, at least

    (20 k² log₂² k)^k

steps. The bound concerns this variable-exponent experiment alone. A faster emitter on arbitrarily large successful k falsifies the assertion. No assumption on P versus NP is used.

Run the following two procedures in parallel on F. First take r=0 and exhaust R73a records of length ceil((15d+h)/16), accepting any checked witness. Second dovetail all two-tape emitters and all positive integers j, accepting a valid assignment accompanying an exact copy of F in a completed output pair. A fixed emitter can include the finished finite description of U₀ literally, so no self-copy theorem is needed. A fixed multitape emitter can first be compiled to two tapes with logarithmic overhead by [Hennie and Stearns, Theorem 1](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/HennieStearns66.pdf#page=9).

At stage i simulate the first i two-tape descriptions in length order, each on every j≤2^i, for floor(2^i/j) steps. Skip output shorter than n before scanning F. The harmonic sum of assigned steps is O(i² 2^i), initialization, counters and fixed-alphabet state lookup cost polynomial in i per step or launch, and checks use sorting in time quasilinear in a candidate length. Thus each stage costs 2^i poly(i+1) plus an initial input scan charged once. Truncate and clean each trial. Interleave the fixed controllers stepwise and compile once more by Hennie–Stearns, folding tapes and reserving native emission until verification. Thus when a fixed emitter succeeds in t steps at sufficiently large k, the replay finishes in O(k(t+1) polylog(k(t+2))) native steps. This bound includes comparisons since t≥n for an actual emitted pair, up to a harmless encoding constant. The first procedure also finishes on a positive F in at most 2^√(19n/96) (n+2)^c steps for an absolute c, absorbing the logarithmic simulation cost.

Any witnessed failure therefore has √(19n/96)>(k−c)log₂(n+2). First this implies n=Ω(k²), then n≥(384/19−o(1))k²log₂² k by resubstitution. Since 384/19>20, the strict slack absorbs the polynomial factors in replay if t≤(20 k² log₂² k)^k. Such a reply would be answered within the deadline. This confirms the two-term obstruction proposed in D73 and sharpens the brute-force length bound using the compressed record. In particular the first term on a fixed program has output length polynomial in log k and the second with a canonical first clock buffer runs in 2^O(k log log k) time. Simulate both, with malformed pairs discarded. A well-formed first pair is solved within the deadline and admits the canonical reply. If a dialogue permits a malformed first pair, give it a fixed default opponent. A valid second challenge would again be answered. This argument does not exclude a third query.

**Applying this to [D73a](../D/cycle73.md) directly.** Its schedule admits any fixed decoder on F and b advice bits. The descriptions admitted by stage j have length O(log(j+2)), their counters fit O(j+1), and the eligibility threshold covers the cost of returning all tapes to their initial state. For b≤j the factor 2^b is exactly paid by dividing each trial's clock by 2^b. The extra compilation to two work tapes only multiplies the aggregate bound by a log factor. The literal verifier can rewind on the unary input as specified. No uncharged copying of U or k is needed. Thus item 2 survives this audit. Apply it to R73a with r=0, b=ceil((15d+h)/16) and polynomial t. Its left side is at most 2^b(n+2)^O(1). Hence the same improved length bound holds for D73's actual table U. Its item 3 and monotonicity then give the same improved time bound as above. This also checks the two-term specialization independently of any particular proof-theoretic extraction.

## Controls, limits and next test

From atg run `python3 -B verify.py --lean` for inherited controls. The following Python 3 snippet checks all 14,641 four-step branch paths, all 216 three-clause/five-name graphs with row degree at least four, and the finite Cauchy bound up to d<200. Expected and observed output was `R73 14641 216`. These checks do not implement the full interpreter. Review the survival of the projected assignment through resolution, rounding at the right endpoint, the per-trial term n²/M², the native sorting and replay clocks and the distinction between projections. The next falsifiable test is whether an encoding for degree-three cores improves the 15/16 coefficient under the same tape budget. No claim of novelty, unrestricted refuter obstruction, or formal independence follows.

```python
from itertools import product, permutations
paths=0
for widths in product((1,2,3),repeat=4):
    radices=[(1<<b)-1 for b in widths]
    grid=1<<((15*sum(widths)+15)//16)
    for digits in product(*(range(r) for r in radices)):
        p,q=0,1
        for r,a in zip(radices,digits):
            p,q=r*p+a,r*q
        x=(grid*p+q-1)//q
        assert 0<=x<grid and p*grid<=q*x<(p+1)*grid
        for r,a in zip(radices,digits):
            y,x=divmod(r*x,grid)
            assert y==a
        paths+=1
graphs=0
for rows in product([v for v in range(32) if v.bit_count()>=4],repeat=3):
    assert any(all(r>>i&1 for r,i in zip(rows,col)) for col in permutations(range(5),3))
    graphs+=1
for d in range(200):
    for h in range(d+1):
        assert 96*(15*d+h)**2<=19*256*(9*d*d+3*h*h)//2
print("R73",paths,graphs)
```
