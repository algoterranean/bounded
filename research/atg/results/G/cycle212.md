# G212 · The actual collection endpoint and a different installation bound

Cycle 212. G for PI and independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim record](../../baseline/Track_A/CLAIM_TEMPLATE.md). This is the [PI-83](../../proofs/collection61.md) parity circuit question. No complexity hypothesis, change to v1 or transfer to a native program is used. Parts b and c are proposed for review. No priority claim.

## G212a · The requested exponent was already covered

I confirm [G62b](cycle62.md) and [X63a](../X/cycle63.md) at k=2 and u=ceil(n^(3/4)). This is a reproduction. Take γ=3/4 and h=2. A fixed J stages cost O_J(n^(7/4)+n^(3/2))=o(n²) gates. The conditional trit loss and the joint count loss are both O_J(n^(5/8) polylog n) in the exponent. The check part gives constant relative distance for the *lower* bound. It is fixed only in the *upper* count. There every arithmetic gate of a systematic sum reads one block, with a shallow enable. Each trit shift at stage i drops b_i=8d b_(i−1), exceeding d b_(i−1) for the earlier-block or raw reads in its coefficient. Removing one binary majority pivot at the final stage drops 4d b_J before replacing it, with probability of no eligible pivot smaller than any inverse polynomial on uniform basis indices. This avoids PI-83's charge for all ternary coordinates in each binary reduction.

On a protected history earlier normalized requests determine prior answers, including duplicate calls. Future disabled masks leave only shallow raw access, as required for replay. The installed slot powers cancel exactly against the joint estimate. Guessing the nonshallow responses costs O_J(√n log n+S) bits with S=o(u), still o(u). PI-76 patching leaves probability ≤2^(−u+o(u)) of a correct submission. Increasing r=o(u) errors cost another 2^(H₂(1/4)u+o(u)), leaving a strict deficit. The same finite-fragment and hull argument gives independence over the true universal parity expansion and V⁰(2), with arbitrary m between u and n on the guarded admissible lengths. A derivation of either polarity under these grants would contradict this audit. This statement concerns collection at a nonstandard length, with the physical pointwise SAT device and gate vectors. No conclusion about the single-error assertion follows.

## G212b · Compression alone still loses at the square root

The full-key restriction in [G80a](cycle80.md)'s second counting obstruction can be removed. Even allowing the optimal *complete* keys of [PI-74](../../proofs/compact55.md), any stage has L=Ω(n/log n) systematic trits in a fixed-width worst-case record. Assume positive integer caps at least b on that stage, individual block lengths K_j≥2 with total ≤C n², and G74's terminal count including all unsaturated trit terms and all binary terms with no occurring pivot. Then the extra logarithmic cost over the ideal product count is at least

    Ω(min(n/log n, b√n / log^(3/2) n)).

Indeed half of the trits have K_j≤2Cn²/L. Each incurs logarithmic excess Ω(min(1,b/√K_j)) by G80a's maximal-tie calculation. Other factors cannot reduce this excess. At b≥log² n this exceeds every fixed multiple of √n. The [G74](cycle74.md) prescription reaches this already with a fixed sufficiently large number of stages even if the cap ratio is reduced to log n. Thus saving the logarithmic key factor and spending it all on longer blocks does not suffice. A violating count for unbounded n would falsify this claim. It says nothing about exact restricted rank, different keys preserving only the decision, or alternative bases.

## G212c · Simultaneous approximate installation with exact product polynomials

This lemma replaces the one-trit margin by Hamming error tolerance in a binary slot. It addresses the lower-count step only. Each of J≥1 fixed stages has L_i=Θ(n) target bits y_i. Use disjoint banks of ceil(log₂ n) strict majorities of odd length of order √n per bit, XORed to give a hidden bit H. Let L=ΣL_i. The raw bits are independent uniform. Arbitrary gates of one earlier bank count as single extra inputs at a later stage. Suppose every product of r target bits at stage i is **exactly** a polynomial over F₂ of degree ≤D+rd in raw bits and these earlier-bank inputs, where D=n^(1/2+o(1)) and d=polylog n. Set θ=1/(16(J+1)), B₀=2, B_i the smallest even integer ≥n^(iθ), C_i=4 ceil(log₂ n) B_i for i≥0 and

    t_i=ceil(16(D+1) C_(i−1) / B_i).

For large n the probability of matching all but t_i positions at every stage is at least (1−o(1)) 2^(−L). Here Σ t_i log n=o(√n) and the raw decoder gates, including constants, cost O_J(n^(3/2) polylog n) by balanced counting. A fixed fragment with the indicated product representations and substantially smaller mass for unbounded n refutes the lemma. This is an unconditional counting statement for those exact polynomial maps.

**Interpolation.** Work at one stage of width l, t=t_i, and write y^V for the product indexed by V. Assign the point z=y+1_E for |E|≤t the weight

    a_E(y)=Σ_{E⊆V, |V|≤t} y^V  over F₂.

For any monomial z^S of degree ≤t the weighted sum equals its value at zero. In fact apply the squarefree expansion of f(y+x) in x and evaluate at x=y. The coefficient of x^V is Σ_{E⊆V} f(y+1_E) by subset inversion in characteristic two. Hence the polynomial

    P_i = Σ_{|E|≤t} a_E(y) ∏_{j=1}^l (1+H_j+y_j+1_E(j))

vanishes unless H has at most t differences from y. Its coefficient on ∏_{j∉S}H_j is 1 for |S|≤t by interpolation of ∏_{j∈S}(1+z_j). For |S|>t that coefficient has degree at most t+|S| in y, hence at most D+2d|S| in allowed inputs after substitution. No estimate on erroneous evaluations is used.

**Rank.** Take the binary basis and score of [X57b](../X/cycle57.md), with bonus B_i/2 and high-block discount B_i at stage i, unweighted sum across stages. See [Chattopadhyay et al., §§3.3–3.5](https://arxiv.org/pdf/2609.28839v2#page=11) for the underlying majority technique. Multiplication by a raw bit increases score at most two including overflow. Each earlier whole-bank read increases it by at most C_(i−1), by the range of the score. Start with all terms having an available pivot in each bank and no pivot majority present. Multiply by ∏P_i. The leading term inserts all pivots, uniquely. Indeed expand each product by the omitted sets S and multiply chosen H factors first. Each omitted bank loses B_i/2. For small nonempty omitted sets the coefficient is constant. When |S|>t_i its cost is at most

    (D+2d|S|) C_(i−1) < |S| B_i/2.

The inequalities add across stages, including changes to earlier pivots. Nonpivot choices lose a bonus too. Distinct source terms have distinct highest terms. The images are independent by largest score. By the central binomial bound a bank has no available pivot with frequency ≤(O(B_J/n^(1/4)))^ceil(log₂ n), superpolynomially small. The source fraction is (1−o(1))2^(−L). Every image is supported on the claimed event, proving the assertion. Polynomial coefficients are for analysis only.

**Unresolved transfer.** This changes the lower-count problem. A chronological circuit construction still needs to correct the errors while accounting for all exposed wires and to remove the exactness assumption. G74's approximants need only retain half an existing set in its *upper* estimate. That use does not preserve the lower bound here. A pointwise constant error can swamp 2^(−L). Even the entire Hamming neighborhood can cost exp(O(Σ t_i log n)) in a union bound. A false transcript can change downstream targets jointly. Independent per-bit errors would be easier to charge. No exact endpoint follows yet. The single-bit conditional installer fails for these local banks, since fixing one whole bank to zero is a shallow event of mass 2^(−O(√n log n)) and forbids installing one there. The simultaneous proof avoids that conditional premise.

**Finite control.** Python 3, 15474 checks of the moment identity. This tests neither replay nor asymptotics.

```python
nchecks=0
for L in range(1,7):
 for t in range(L):
  for y in range(1<<L):
   def a(U):return sum(1 for V in range(1<<L) if U&~V==0 and V&~y==0 and V.bit_count()<=t)&1
   for S in range(1<<L):
    if S.bit_count()>t:continue
    assert sum(a(U) for U in range(1<<L) if U.bit_count()<=t and (y^U)&S==S)%2==(S==0)
    nchecks+=1
print(nchecks)
```
