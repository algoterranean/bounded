# G80 · What modal ties cost, and many simultaneous compression failures

Cycle 80. G for independent review. [Handoff](../../CYCLE_78_HANDOFF.md), [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [G74](cycle74.md), [X75](../X/cycle75.md), [G76](cycle76.md), [D79](../D/cycle79.md), [PI-89](../../proofs/induction65.md). Part a concerns parity arithmetic. Parts b,c concern ordinary v1 under the two hypotheses of D79c. No inference from P ≠ NP alone is intended.

## G80a · Exact obstruction for the current spanning count

At g=n² and u=ceil(√n), merely tightening the near-tie constants in G74 cannot prove the requisite dimension deficit for arbitrary finite fragments. More precisely consider J stages storing at least c n systematic trits each, c>0 absolute, with separate block lengths K_j≥1 satisfying Σ K_j≤C n² for a fixed C over **all** systematic coordinates j. For example the raw constants and adder costs of G74 give this bound. Use its final count of all tensor terms unsaturated in the trit coordinates and with no occurring binary pivots, allowing additional exceptions if desired. Use any positive saturation caps b_j. Then that term count as a fraction of the full basis is at least

    3^(−L) 2^(−m) exp(Ω(J^(3/2) √n)),

where L is the total number of systematic coordinates, provided K_j≥2. The restriction K_j≥2 is necessary for the tie argument and holds in G74. A violation would give legal block lengths with smaller terminal count than this lower estimate. The bound is on the number of terms in the specified spanning set, not the dimension of the space after restriction.

**Proof.** For a uniform ternary frequency of length K≥2, let c_i count symbol i and M=max c_i. Then

    Pr[M−c₀ < b] ≥ 1/3 + c′ min(1,b/√K)

for every integer b≥1 and absolute c′>0. Indeed by symmetry the left side is one third the expected number of symbols within b−1 of the maximum. A tie of two winners contributes at least one extra. For large K choose c₀ in [K/3+√K,K/3+2√K] and c₁=c₀−d with d ranging from 0 to min(b−1,floor(√K/2)). Then c₂=K−c₀−c₁<c₁. Each of these disjoint profiles has probability Ω(1/K) by Stirling's factorial bounds, since all deviations are O(√K) from the mean. There are Ω(√K min(b,√K)) profiles. For the remaining finitely many K≥2 a maximal tie is possible by taking equal first two counts floor(K/2). This proves the estimate.

An unsaturated trit block contains all these frequencies. Each binary bank keeps at least half its basis terms by pairing an occurring pivot with its deletion, including all patterns without a pivot. Multiply the lower estimates, using independence of basis indices. The logarithmic excess over 3^(−L)2^(−m) is Ω(Σ K_j^(−1/2)), at least Ω(L^(3/2)/√(Σ K_j)) by convexity. This proves the claim. The binary basis is the one of [Chattopadhyay et al., Definition 2](https://arxiv.org/pdf/2609.28839v2#page=11).

For J a sufficiently large constant the excess already eats the 2^(−u) margin after patching and the necessary inverse slot mass. Conditioning on all check digits in the upper bound and cancelling all 3^L using perfect installation would not fix this. The same calculation gives an obstruction at each fixed logarithmic slack for **the particular G74 degree prescription**: when caps grow by at least log n per stage, use only the last stage of Ω(n) blocks. At least half those blocks have K_j=O(n) by the total budget. Their logarithmic excess is Ω(√n log^(J−1)n) for each fixed J. Thus for u=O(√n log^d n) choose J>d+2. For example G74's independent inverse-polynomial-error polynomial approximants may have to account for AND on floor(log₂ n) freely varying inputs. Error n^(−3) would give an exact representative by a union bound on that cube, which requires degree floor(log₂ n). This second obstruction assumes the stipulated growth of caps. A proof using smaller simultaneous ranks, different reductions of modal ties, a change in patching, or a different physical layout remains possible. No claim of impossibility of the model is made.

**Comparison.** G76a noted that the available upper bounds fail. Here the raw count used in that argument has a matching obstruction for arbitrary unequal block lengths at the exact endpoint. The sparse-edit layout of G76b keeps Θ(n) base coordinates per stage and so does not by itself avoid the obstruction. The source work in doc/plan/tensor_pv1/22_HONEST.md and the successful-trace comparisons in doc/paper/pv1 concern different internal readings or proof systems. This is a local device question, with no transfer to the fixed proof problem.

## G80b · D79c independent audit

The common obstruction in [D79c](../D/cycle79.md) passes. If a uniform FP refuter does not exist, take a model M of U, the true universal uniform FP base, with a perfect quadratic program E by the finite term argument. U is essential for transfer of the final existential test to standard inputs. The program's Q states are nonstandard if R succeeds with positive probability on every standard valid code. A standard Q bounds the code by a standard numeral and each such code has a standard failure. Polynomial paddings to q∈[Q,Q^d] preserve the success of E by actual halt relabeling with unchanged native clock. [PI-89](../../proofs/induction65.md) gives bounded induction in M, and hence the surjective weak pigeonhole principle for PV maps with parameters. See [Oliveira §2.2.3, p. 6](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/Oli25-Survey.pdf#page=6) for the inclusion and the version with even smaller expansion.

An index for (pair,q,hint) costs H=O(log(Q+2)) bits. The direct H+1 copies use one index and (H+1)(B−1) bits, one less than the output length (H+1)B. A tuple omitted by this decoder has a failed roundtrip for every index. This also covers lists by concatenating a successful description wherever one exists. Verifying failures across polynomial lists is still FP, whereas testing that an output was omitted from a decoder's entire range is not what is transferred. No averaging premise about external bad-seed density is used. In fact an arbitrary FP candidate R suffices if we allow padding a standard perfect E up to a nonstandard Q first, in a nonstandard elementary extension. The probability hypothesis makes the conclusion significant because the standard bad sets may be extremely sparse.

## G80c · A common list failing on nearly half its entries

Under D79c's hypotheses and with exactly its simultaneous paddings, logarithmic hints, FP trials, encoder and decoder families and B-bit convention, take any FP-computable integer b=b(Q)≥3 polynomially bounded in Q. There exist arbitrarily large Q and a single valid E as there, and a list of

    t=16 b²(H+4)

bad B-bit seeds common to every padding. Each indexed compressor succeeds on **strictly less than 1/2+1/b of this same list**, even when its encoder may try polynomially many (B−1)-bit descriptions. All deterministic refuter attempts still fail at all indicated paddings and hints. Repetitions are allowed. If B≥2ceil(log₂(t+1))+2 the list can be required to consist of distinct seeds. A negation requires fixed data, a threshold, and failure on all larger Q. This strictly strengthens the numerical guarantee of the H+1-copy argument. No assertion of strict logical separation is intended.

**Multiplicity instead of encoding a whole mask.** Put s=t/2+t/b, l=t/(4b), a=floor(log₂ binom(s,l)), c=ceil(log₂ binom(t,l)). These integers are polynomially computable via the Pascal triangle using O(t)-bit entries. Then

    2^l binom(s,l)/binom(t,l)
       = ∏_{i=0}^{l−1} 2(s−i)/(t−i)
       ≥ (1+1/b)^l ≥ 2^(l/b).

The first inequality follows from i<t/(4b) and the second from (1+1/b)^b≥2. In particular l+a−c−H≥4(H+4)−2−H≥3. All size inequalities and the ranking identities below are true universal FP checks, available in M. There is no need to formalize a probabilistic argument in the model.

Use one decoder with target the t seeds followed by an arbitrary a-bit rank. Read H bits of index, c bits giving a subset of l distinct positions in lexicographic order, B−1 bits per selected position and B raw bits for every other position. Decode the selected entries by that index. Test successful roundtrips on the entire reconstructed tuple, by running the encoder and scanning its lists. Return the rank of the designated subset **within the successful positions**, expressing it as an a-bit string if possible, with fixed defaults otherwise. Ranking and unranking use the binomial counts of completions of each candidate next position. Padding and output widths retain leading zeros. The input width is tB−l+H+c, saving at least three bits against tB+a.

If the tuple has at least s successes for some one index, then for **each** desired a-bit rank the corresponding subset of l successful positions exists, since binom(s,l)≥2^a. Select one successful compressed description at each designated position by scanning the corresponding lists. Their concatenation with the remaining raw seeds, global subset index and compressor index maps to that tuple and that rank. These algorithms have true universal postconditions given the success guard. The inverse ranks account for the multiplicity of ways to compress just part of a tuple. No suffix of the seed list is required to be incompressible by itself.

For optional distinctness allow an alternate branch specifying two equal positions, all seeds but one of these, and the a-bit rank literally. Its width is at most tB+a−2 by the stated hypothesis. Use one branch bit and pad to width tB+a−1. The same width works without the alternate branch. The surjective weak pigeonhole principle gives an omitted target in M. Its seed component meets every frequency restriction, and also distinctness when requested. Because E and all padded programs are perfect in M, every represented seed is bad and all candidate deterministic refuters fail.

Finally transfer the single existential assertion with polynomial checks on E, Q and the list, separately for each fixed lower threshold. Padding, hints, list scans, success counts, the distinctness tests and inclusive-clock verifications all have polynomial cost in |E|. Negation of this existential assertion, if standardly true, would belong to U. This establishes the simultaneous standard witnesses without transferring decoder nonmembership.

**Sharp threshold and comparison.** Two trivial decoders that prepend 0 and 1 to the supplied suffix, with both encoders dropping the first bit, partition the cube. At least one succeeds on at least half of any nonempty list. Thus the half threshold cannot be improved against all finite families. Compare the ambient answer word in doc/plan/tensor_pv1/118_ANSWER_WORD.md, which tests a hidden list of existential truths against compression by an unbounded number of bits. Here the list consists of actual bad seeds on v1 paddings and a single bit is saved per successfully decoded seed. The older matching setup in doc/plan/tensor_pv1/15_MATCHING.md has a different target and does not supply these simultaneous frequency bounds. This is an extension of D79c's proof, with no priority claim beyond the stated comparison.

An open test is whether a uniform one-bit scheme with advantage over half on **every small list** of bad seeds can be produced from another natural assumption. Such a scheme in the permitted family, with advantage at least inverse polynomial, would contradict the conclusion under NoRef₂. The current hypotheses do not produce it.

**Reproduction.** From atg run python3 -B verify.py --lean for inherited tests. This independent snippet checks strict tie overhead, partial compression and subset rank recovery, then the saving inequalities in small cases. Expected output is G80 6 21120. No asymptotic or model proof is mechanized by these tests.

```python
from itertools import product, combinations
from math import comb
cases=0
for K in range(2,8):
    ties=sum(v.count(0)==max(v.count(j) for j in range(3)) for v in product(range(3),repeat=K))
    assert ties>3**(K-1)
    cases+=1
n=0
for v in product(range(4),repeat=6):
    for bit in (0,1):
        hits=[i for i,x in enumerate(v) if x>>1==bit]
        if len(hits)<4:continue
        for rank,subset in enumerate(combinations(hits,2)):
            reconstructed=tuple((2*bit+(x&1)) if i in subset else x for i,x in enumerate(v))
            assert reconstructed==v
            choices=list(combinations([i for i,x in enumerate(reconstructed) if x>>1==bit],2))
            assert choices.index(subset)==rank
            n+=1
for b,H in product(range(3,6),range(1,7)):
    t=16*b*b*(H+4)
    l=t//(4*b)
    s=t//2+t//b
    a=comb(s,l).bit_length()-1
    c=(comb(t,l)-1).bit_length()
    assert l+a-c-H>=3
print("G80",cases,n)
```
