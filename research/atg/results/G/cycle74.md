# G74 · Paying once for all earlier SAT replies in a physical device

G, Cycle 74. Proposed proof for independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex), [PI-83](../../proofs/collection61.md), [A57b](../A/cycle57.md), [G62](cycle62.md), [G67](cycle67.md), [PI-91](../../proofs/local69.md), [Z69](../Z/cycle69.md), [L71](../L/cycle71.md). No complexity assumption. The ordered gates are charged, including constants, masks, comparison and selection wires. There is no change to the v1 words or SAT verifier and no new claim about a native clock.

## G74a · Grouped reduction at every stage

Fix a finite number J of installation stages and the fixed polynomial size and constant depth bounds of a parity monitor. Let K=ceil(n^(1+η)) for any fixed 0<η<1/2. At each stage use Θ(n) systematic trit blocks of length K with check part from G62a. Take m≤n binary label banks from G67b. Let D=n^(1/2+o(1)) dominate the amplified transcript degrees below. There is a fixed δ>0 depending on η,J such that in the original product measure

    Pr[all slots installed with correct normalized keys and decisions,
       all m patched predictions correct]
    ≤ 3^(−Σ_i L_i) 2^(−m+O(n^(1/2−δ))).

Here L_i counts trits per slot, J can also designate an arbitrary fixed prefix, and the patch and all discrepancy indices are fixed. A falsifier beats this bound at arbitrarily large lengths for one fixed fragment and permitted targets for every δ. The targets at i see arbitrary shallow functions of all raw data, all earlier full responses and actual deterministic SAT witnesses as specified below. They cannot use later decoder wires directly.

**Physical layout.** The slot stores the full normalized n-bit word, active bit and true decision, padding invalid or inactive cases as in PI-83. No assignment need be stored in the circuit. The extra symbol for an individual response supplies one actual witness on acceptance. Choose this consistently by the deterministic first-singleton rule of Z69, depending only on the requested word, outside the old schemes. The full evaluation is of the actual one-output circuit. Mask before decoding and stop at first active match. Install every slot, including repeated and inactive records. Earlier requests stop, or take the prescribed external guard default, before later decoding. The complete earlier vectors can therefore be reconstructed by truncation, with future arithmetic wires disabled but raw fields visible. Use a fixed provisional default on failure of this truncation.

Condition on all check digits for the **upper** estimate. Then each trit equation is a systematic block sum equal to one target trit minus a constant. Exposed arithmetic wires of an earlier stage are constants or functions of individual earlier systematic blocks. A shallow enable selects the relevant case. Use the bitwise equality and AND subtrees and first-match circuit of G62a. With the true earlier decisions available, every comparison, gate and selection is shallow on these symbols, even for a new word matched against all earlier slots. Compose through J fixed stages. No such conditioning is used for the lower estimate.

**Product polynomials.** For stage i approximate its target coordinates as shallow functions of raw bits, atomic functions of individual earlier blocks, and guessed earlier SAT responses. For the final predictions use stage J+1. An earlier response uses s=O(√n log(n+2)) bits for the G67a certificate with zero-filled gaps. A deterministic choice for each requested word exists by the fixed list of affine maps from Z69. For each dimension consider independent maps to a zero bucket. For a nonempty set of M certificates a map at output width ceil(log₂(2M)) isolates a particular member with probability ≥1/(8M). Isolation events are disjoint. Thus polynomially many maps suffice simultaneously for all words by a union bound. Choose the first singleton and default on empty.

At each fixed input, approximate all candidate tests for one request at a true preceding prefix to error less than 2^(−s−O(log n)) per candidate, paying O((s+1)polylog n) degree by exact majority of independently sampled shallow polynomials. Take a union bound. Determine nonempty and nonsingleton buckets by OR over candidates and distinct pairs, then first singleton and empty default, by probabilistic OR tests over the binary field. In an OR with any number of children, O(log n) random linear forms yield inverse-polynomial error and degree O(log n) in their bits. There are only polynomially many buckets. Record the selected bucket index and check the guessed member, or the default. Share the approximations across proposed responses at the same prefix. For each actual input, accuracy is needed only at the true prefixes of the J requests. The first false reply in every alternative transcript is excluded at one of these prefixes. This is the [L71a](../L/cycle71.md) argument with only one search block. Optional unique circuit vectors of total length n^(1/2+o(1)) can be handled by testing their shallow validity at a true prefix with error below the reciprocal of 16J times the number of guessed vectors, by the same amplification. Invalid shapes use deterministic defaults.

Multiply the prefix tests for a single transcript w through stage i−1 to obtain T_{i,w}. The degree is at most D=n^(1/2+o(1)) since J is fixed. Approximate the trit indicators of the stage-i target on guessed w to inverse-polynomial error by polynomials of degree d=polylog n, counting each earlier block input as a single read. The same applies to binary predictions. With pointwise probability at least 1/2, all prefix tests at the true invocations and all targets for the actual histories are correct simultaneously. Fix coins retaining at least half the successful points. On the retained points, for any product of t target characters or bits at the same stage, the polynomial

    Σ_w T_{i,w} ∏_{j=1}^t P_{i,w,j}

computes that product, with degree at most D+td. Here P is the corresponding character of the target via its three indicators over F₄, or the bit itself. The only nonraw extra inputs in this formula are individual earlier block functions. The exponential sum is used only for dimension counting. This does not include an arbitrary function of a whole earlier slot.

**Score.** Choose θ=η/(8(J+1)), b₀=2 and b_i=ceil(n^(iθ)) for i≥1. Use the systematic trit characters from G62a and the binary majority basis of [X57b](../X/cycle57.md), as in [Chattopadhyay et al., §3.3, Definition 2](https://arxiv.org/pdf/2609.28839v2#page=11). For a stage-i trit block give its frequency the score

    min(b_i, max_j count_j − count_0).

A raw edit costs at most two. An arbitrary function of one stage-j block costs at most b_j on every summand. Use the binary score of G67b on each disjoint label bank, with B even of order √ℓ/log n and ℓ of order √n/log^c n, same unary compilation. In an odd block of length 2p+1 take monomial sets of sizes a≤p with optional majority. Mark a>p−B high, choose the first nonhigh block as pivot, if any. Sum

    2 max(0,a−p+B) − B 1_high

over blocks and add B/2 for an occurring pivot majority. Raw multiplication costs at most two, including overflow. Crossing the high threshold or reexpanding a top-degree block to a low one pays for any pivot change. The two bases tensor over F₄. Sum all scores, without another stage weight.

**Simultaneous reductions.** Whenever at least t_i=ceil(8(D+1)b_{i−1}/b_i) systematic blocks at stage i are saturated, shift exactly t_i of their frequencies to make zero modal. This removes t_i b_i. The inverse characters of the shifts are a product of t_i stage-i target characters on the successful points. The product polynomial above costs at most

    (D+t_i d)b_{i−1} < t_i b_i

eventually, since d b_{i−1}/b_i tends to zero. This is where separate reductions of individual trits would fail. At the binary stage remove t_*=ceil(8(D+1)b_J/B) occurring pivot factors together. Substitute each by its label plus the nonpivot majorities in that bank. Multiply nonpivot factors first, preserving the pivot and its monomial sets. The product of at most t_* label predictions costs at most (D+t_*d)b_J<t_*B/2, by Jθ<1/16 and B=n^(1/4−o(1)). Both operations strictly decrease score on every resulting summand.

Induction spans all restrictions by terms with fewer than t_i saturated blocks per stage and fewer than t_* pivot factors. The unsaturated fraction per trit block is at most 1/3+O((b_i+1)/√K) by the zero-modal near-tie count in G62a. Binary banks with no available pivot have superpolynomially small fraction by the central binomial bound applied to ceil(log₂ n) independent blocks. The fraction with no pivot factor is thus 1/2 plus a superpolynomially small error. Allow exceptions by choosing their indices. The logarithmic dimension loss over the main factor is bounded by

    O_J(n b_J/√K + (1+t_*+Σ_i t_i)log(n+2)).

For J≥1 these exponents are at most 1/2−η/2+Jθ, 1/4+Jθ+o(1) and 1/2−θ+o(1), respectively. For J=0 only the binary estimate is needed. In particular one may take δ=θ/3. Absorb the factor two from fixing coins, then average over all check digits. This proves G74a.

## G74b · A square-root omission with an internal SAT device

For every fixed rational k>2, take u≤m≤n with u≥n^(1/2−o(1)) under the shallow guards or certified dimensions of PI-83 on an unbounded admissible sequence. In particular u=ceil(√n) or ceil(√n/log n) works. Then the PI-83 implication for devices with at most n^k gates is independent in the true nonuniform universal AC⁰[2] expansion and its V⁰(2) reduct. The negative model can also supply full evaluations of every circuit through S=ceil(√n) gates on at most S inputs. The r=o(u) increasing-error version holds as well. A refutation would be a proof of either polarity under these conventions.

Take 0<η<min(1/2,k−2). For each fixed finite fragment, give the slots the G62a systematic layout with K=ceil(n^(1+η)). Each costs O(nK+n^(1+1/h))=o(n^k) gates for fixed h≥2 by block summation and the check transform. Although G62a restricted its statement to γ<1, the systematic gate count and wire audit hold without that restriction. For the lower bound apply [A57b](../A/cycle57.md) directly at γ=1+η, with n log^C n degree chosen after the fragment. On each nonnegligible monitor cell the conditional probability of the requested slot is at least

    3^(−L_i) exp(−O(n log^C n/√K)).

Use the cell cutoff exp(−n log³ n) as in PI-83, increasing C to cover the product of enough approximants. A57b applies to the complete matrix because its check part guarantees fixed relative distance. This step averages both parts of the code and only varies the current physical bank.

Follow the chronological replay of [PI-83](../../proofs/collection61.md). Ground response calls to the device return its evaluated vector and the hash-selected actual witness upon acceptance. When editing slot i freeze the list inputs and all other banks. Preserve normalized requests through i, prior flags and discrepancy bits, and the normalized inputs to earlier auxiliary evaluations. Given their old requests, all previous witnesses and auxiliary outputs are fixed constants. On the protected history, earlier physical evaluations use truncated slots only. Earlier arithmetic values conditional on enable are constants, and any effects of the edited raw bank are shallow. Thus the monitor cell is an AC⁰[2] test, and equality of protected inputs forces the previous replies again, in order. Repetitions use the first match. Each new slot installs the normalized request and decision, with invalid and inactive defaults. The chosen SAT witness depends only on the normalized word and need not be stored in any bank. The number of monitor cells is at most exp(O_J(n log n)), including the normalized S-gate auxiliary circuits by [PI-83](../../proofs/collection61.md). The discarded tiny-cell mass is negligible even after the preceding likelihood changes.

At a disagreement test, density with respect to the original product law is at most

    3^(Σ_i L_i) exp(O_J(n log^C n/√K))

over the installed prefix. Fix earlier discrepancies in polynomially many ways. A patch family of O(m 2^(m−u)) choices supplies all possible missing coordinates by PI-76, and any successful submission admits one such patch realizing every label. Apply G74a for each patch. The slot powers cancel, leaving probability ≤2^(−u+o(u)). Increasing tuples cost another 2^(H₂(1/4)u+o(u)) by [PI-77](../../proofs/correction56.md), still negligible. Pick a discrepancy externally where one exists, protect its guard and the relevant bits for the next edits and proceed. Thus every finite fragment has a standard realization. Compactness and the ground hull of PI-83 preserve all the indicated evaluations and the chosen discrepancies. At each represented word acceptance gives a represented assignment, and each represented verifying pair forces acceptance. The list defeats every represented submission. Standard truth follows by finite concatenation and soundness excludes the other proof.

**Approaching the exact gate budget.** The same proof works with n²H(n) gates, for any certified H≤n^(1/2) growing faster than every fixed log power, with u≥√n/H^(o(1)) and S≤√n H^(o(1)). Use K=ceil(n√H), b_i=ceil(H^(i/(32(J+1)))) for i≥1. The physical cost is o(n²H), n b_J/√K≤O(√n H^(−7/32)), and the t_i loss is at most √n H^(−1/(32(J+1))+o(1)) per stage including log factors. The binary loss is at most n^(1/4+o(1))H^(1/32+o(1)). The conditional estimate is O(√n H^(−1/4) log^C n) on the logarithmic scale. All are o(u) after fixing J. For example H=2^ceil(√log₂ n) works with the square-root submission. This extension uses the same finite estimates with actual M=Θ(nK) in A57b, where the proof uses polynomially bounded K and D=o(M).

At exact n² gates this argument leaves the conditional and near-tie losses on the order of √n times log powers or larger. It resolves only the witness cost obstruction for slightly larger devices. No single-challenge implication, cofinal device assertion or fixed native solver follows. The next test is an exact quadratic-size conditional installation rule with o(√n) logarithmic loss.

**Reproduction.** Run python3 -B verify.py --lean from atg for the inherited suite. The finite Python check below verifies the trit score inequalities for small blocks and the joint shift identity for two blocks. It does not test the asymptotic estimate or the model transfer.

```python
from itertools import product
def gap(v):
    return max(v.count(j) for j in range(3))-v.count(0)
def rotate(v):
    d=max(range(3),key=v.count)
    return tuple((a-d)%3 for a in v),d
def dot(v,x):
    return sum(a*b for a,b in zip(v,x))
count=0
for n in range(1,6):
    for v in product(range(3),repeat=n):
        assert not gap(rotate(v)[0])
        for j,a in product(range(n),range(3)):
            assert abs(gap(v)-gap(v[:j]+(a,)+v[j+1:]))<=2
            count+=1
blocks=list(product(range(3),repeat=2))
cnt=0
for v,w,x,y in product(blocks,repeat=4):
    u,d=rotate(v)
    z,e=rotate(w)
    assert (dot(v,x)+dot(w,y)-dot(u,x)-dot(z,y)-d*sum(x)-e*sum(y))%3==0
    cnt+=1
print("G74",count,cnt)
```
