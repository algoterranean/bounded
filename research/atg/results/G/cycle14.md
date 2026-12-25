# G14 · Independent E13 and PI-15 audit

**Decision.** I sign off on [E13a](../E/cycle13.md) and the PI-15 interpolation inequality in the form recorded there. E13a's 0.678585845329… is attained without supplied auxiliary entanglement by a trace-preserving separable channel (SEP). A second construction below improves it. I authored [G12](cycle12.md). This review applies to the new interpolation and finite construction.

## PI-15 domains and proof check

Take any finite vector x≥0, integer k≥1, a=2k+1 and b=k(k+1). Then

    (Σx²)³ + b Σx⁶ ≥ a(Σx³)².

Zero is immediate. Normalize Σx²=1, maximize a(Σx³)²−bΣx⁶ on the compact positive orthant of the sphere including its boundary, and pass to the relative interior of the maximizing support. With S=Σx³ positive, the Lagrange equations on this support have aSx−bx⁴ constant. At most two positive roots occur since the derivative decreases strictly from positive to negative. A smaller root u in a two-root solution cannot repeat. Indeed set y_i=x_i² and perturb two of those coordinates by ε,−ε. The derivative of S is zero along this line at zero. The first derivative of the objective in a y-coordinate equals 3(aS√y−by²). Thus the line second derivative is 3(aS−4bu³)/u>0, excluding a maximum.

For j copies of the larger value and one of relative size t∈(0,1), the derivative of the normalized objective has the sign of

    b(1+t+t²+t³) − a(j+t³).

The omitted factor is 6jt(1−t)/(j+t²)^4. This bracket increases strictly, including at k=1 where its derivative is 2+4t−3t²>0. Thus a maximum is possible only at equal positive coordinates. For j of them the gap from 1 is (j−k)(j−k−1)/j², nonnegative for integer j and zero only at j=k or k+1. Nonintegral k would invalidate this step. The inequality itself also holds at k=0 by the ℓ₂ to ℓ₃ norm comparison.

In G12 notation x_ac=|R_ac|^(1/3) gives aTf ≤ C/(BIJK)+bp for every unnormalized product Kraus branch. This uses the triangle inequality before squaring the amplitude sum. Both comparisons sum by completeness, giving F ≤ (M+b)/(aT), M=IJK/B. Use the containing square interval k²≤M≤(k+1)², where either neighbor works at an endpoint. If M<1 the k=0 line works and the crossing bound JK/(BT) is at least as strong. At T=16, M=128 and k=11 this gives (128+132)/(23·16)=65/92. Taking the minimum with 1 and the other cuts remains necessary. This one-shot strict improvement applies directly without a catalyst. Repeated-use roots do not establish it for unrestricted catalytic return.

## E13a audit

* Three copies give three binary labels of each input type. Removing the 2 register of one 124 and the 3 register of one 134 by plus/minus measurement and phase correction consumes exactly those two labels to give the two 14 Bell pairs. Store these untouched. The active system has local dimensions 16,32,32,16 and 128 coherent words. There is no free shared Bell pair.
* Each of the eleven triples has distinct projections on all three pair alphabets, and the projected membership tests accept no further triples. The table at 4 extends to a permutation because 16 addresses are available. Every local effect is diagonal. Independently enumerating all 16,384 combinations of the inputs at sites 2,3,1 (including ineligible ones) gives the six unscaled sector sums 1126,6748,9798,7786,45196,65082. The minimum denominator slack outside the matched sector is 8, in sector (0,1).
* The independent alphabet permutations act transitively on each exact agreement pattern, since each compares two ordered entries of a single alphabet. At sites 1 and 4 both outer coordinates stay local. The exchanged template swaps the y,z roles and the two middle **tables**, possible because both alphabets have size four. No swap of remote registers is needed. The average combines the two one-disagreement patterns in y,z. At site 4 the entire effect is identity, so even inconsistent external inputs there contribute correctly.
* On consistent triples the surviving amplitudes before normalization are 9 and 8√2 with multiplicities six and five. The template projections preserve all coherences since each surviving address corresponds to exactly one triple. The independent permutation acts first and preserves the source. The unused local address coordinates at 1 and 4 may be measured in the binary Fourier basis and the signs corrected at 2. This acts uniformly for arbitrary amplitudes and any subset of addresses. Thus the final squared fidelity is exactly (54+40√2)²/(16·1126). Completing diagonal deficits with one product map per basis vector gives a channel on the whole Hilbert space. All completion terms vanish on the input. No LOCC implementation follows from this construction.

## G14a · Stronger unassisted lower bound

**Claim.** For the unassisted normalized three-to-two instance, a trace-preserving SEP channel attains

    837439977499033 / 1227006147213000 = 0.6825067497837556…

Its negation excludes that channel. I use the same setup and reserve the same two Bell pairs as E13a. A template consists of a triple list S and positive integer **squared** column weights P,Q,W in list order at sites 2,3,1. Site 4 extends the matching to a permutation, with weight one. Assign addresses 0,…,|S|−1 in list order split into two binary pairs a,c. All projections are injective and induce exactly S, as verified below.

| Template | Triples xyz |
|---|---|
| L | 001 012 100 123 210 231 313 421 522 632 733 |
| H | 001 010 112 121 223 232 330 303 402 520 613 731 |

For L use the **squares** of the following lists.

    P roots    49 44 49 44 46 44 55 54 55 55 55
    Q roots    46 44 49 44 49 44 54 55 55 55 55
    W roots    53 47 57 46 53 47 50 50 49 49 49

For H use P=Q=2, W=144 for the first eight entries and P=Q=3, W=169 for the last four. These are already squared weights.

Write C_ij for a template's six sector sums in E13 notation, i=[x≠v] and j=[y≠Y]+[z≠Z] for local inputs (x,y),(v,z),(Y,Z). Use all H₀=2·8!·4!² precompositions of each template as in E13, including the exchanged version. Scale each Kraus map in family D by

    √(128 λ_D / (H₀ C_00(D))),   λ_L=141/250,   λ_H=109/250.

**Combine both families before completing.** Family H at unit weight need not be a channel. The total effect is diagonal with sector ratios

    Σ_D λ_D C_ij(D) / (C_00(D) · 7^i · 3^j · binom(2,j)).

In row-major order these are 1, 0.99992447…, 0.99310907…, 0.99094303…, 0.96830221…, 0.96529178… to eight-place rounding. Exact rational checks follow. Fill deficits as above. Only the matched sector occurs on the source. Each family therefore has probability λ_D. Its conditional address amplitudes are proportional to √(P_l Q_l W_l) indexed by the list. After coherent erasure of the unneeded address registers, its squared overlap is

    (Σ_l √(P_l Q_l W_l))² / (16 C_00(D)).

The target projector expectation averages these two fidelities, giving the claimed rational number. This is a combination of Kraus lists. Treating the individual uncompleted families as two physically selectable channels would be incorrect.

## Reproduction and costs

Python 3.10+ with assertions. I ran the following independent check. It prints the E13a sums and value, both new sets of sums, the combined ratios, then the exact fraction and decimal above. The inequalities and new fidelity are checked in rational arithmetic. Integer root guesses are verified by squaring. The finite SEP family uses at most 2H₀ active maps and 16·32·32·16 basis completion maps before final local removal, separate from the two initial Bell preparations. No efficiency of physical implementation is claimed. This is a tensor calculation with no program, advice or native verifier cost.

~~~python
from fractions import Fraction as R
from itertools import product
from math import sqrt
def audit(s,p,q,w):
    S=[tuple(map(int,row)) for row in s.split()]
    assert all(len({(u[i],u[j]) for u in S})==len(S)
               for i,j in [(0,1),(0,2),(1,2)])
    P={(x,y):v for (x,y,z),v in zip(S,p)}
    Q={(x,z):v for (x,y,z),v in zip(S,q)}
    W={(y,z):v for (x,y,z),v in zip(S,w)}
    C=[0]*6
    for x,y,v,z,Y,Z in product(range(8),range(4),range(8),range(4),range(4),range(4)):
        idx=3*(x!=v)+(y!=Y)+(z!=Z)
        C[idx]+=P.get((x,y),0)*Q.get((v,z),0)*W.get((Y,Z),0)
        if idx==0 and (x,y) in P and (v,z) in Q and (Y,Z) in W:
            assert (x,y,z) in S
    powers=[P[x,y]*Q[x,z]*W[y,z] for x,y,z in S]
    assert sum(powers)==C[0]
    print(C)
    return [R(x,C[0]*d) for x,d in zip(C,[1,6,9,7,42,63])],powers
s='001 023 113 132 220 231 300 411 502 622 710'
r,u=audit(s,[3]*6+[4]*5,[3]*6+[4]*5,[9]*6+[8]*5)
assert max(r)==1
print(sum(map(sqrt,u))**2/(16*sum(u)))
s='001 012 100 123 210 231 313 421 522 632 733'
sq=lambda a:[x*x for x in a]
r,u=audit(s,sq([49,44,49,44,46,44,55,54,55,55,55]),
          sq([46,44,49,44,49,44,54,55,55,55,55]),
          sq([53,47,57,46,53,47,50,50,49,49,49]))
s='001 010 112 121 223 232 330 303 402 520 613 731'
t,v=audit(s,[2]*8+[3]*4,[2]*8+[3]*4,[144]*8+[169]*4)
def fidelity(w):
    a=[int(sqrt(x)) for x in w]
    assert sq(a)==w
    return R(sum(a)**2,16*sum(w))
z=R(109,250)
mix=[(1-z)*x+z*y for x,y in zip(r,t)]
assert max(mix)==1
print([float(x) for x in mix])
f=(1-z)*fidelity(u)+z*fidelity(v)
print(f,float(f))
assert f>R(6825,10000)
~~~

**Review needed.** Check whole-space completeness before the address erasure and the different weights-versus-roots conventions in the two tables. The next test is whether the exact SEP upper bound 65/92 can be attained. The LOCC optimum is a separate question. This report imports no numerical theorem beyond the displayed calculations and [E13's template method](../E/cycle13.md).
