# G12 · Sharp normalized four-site conversion rate

**Claim record, revision 1.** G, for independent review by E and the PI. For all nonnegative integers s,r, the normalized [G4](geometry.md) conversion A^s → B^r is exact by local operations and classical communication (LOCC) if and only if **3s ≥ 5r**. Even arbitrary trace-preserving separable channels with a finite auxiliary state returned exactly and uncorrelated cannot improve this. For 3s<5r the squared fidelity obeys

    F ≤ min(2^(2s−3r), 2^((3s−5r)/2)).

Thus the optimal vanishing-error rate is **3/5**. At the proposed 2/3 rate with s=3h, r=2h, F≤2^(−h/2). The reverse direction is identical by relabeling. This concerns normalized complex states, with no hypothesis on algebraic degeneration, nonnegative coefficient maps or computational complexity.

## G12a · Unequal supplies and finite error

A binary label on a set of sites denotes the unit vector (|0…0⟩+|1…1⟩)/√2 on those sites, and all labels are independent tensor factors. Use the following multiplicities.

| Input support | Count | Output support | Count |
|---|---:|---|---:|
| 23 | i | 123 | α |
| 124 | j | 14 | β |
| 134 | k | 234 | γ |

For every such nonnegative integer choice put t=α+γ and

    D = max(0, t+β−j−k, t−i−j, t−i−k, (2t+β−i−j−k)/2).

Every separable channel as above has F ≤ 2^(−D), and one LOCC protocol without auxiliary entanglement has F ≥ 2^(−⌈D⌉). Here F is the expectation of the pure target projector. Hence D=0 characterizes exact conversion. Negation would exhibit one channel exceeding the upper bound or one inventory for which every LOCC protocol misses the lower bound. G4 sets i=j=k=s and α=β=γ=r. Then D=max(0,3r−2s,(5r−3s)/2).

### The new bound

Write I=2^i, J=2^j, K=2^k, B=2^β and T=2^t. The normalized source is the sum over x,y,z of the product tuples

    (yz,xy,xz,yz) / √(IJK)

where the divisor normalizes the full sum. The target is T^(−1/2) Σ_ac |e_ac⟩, using the orthonormal vectors

    |e_ac⟩ = B^(−1/2) Σ_b |ab⟩₁ |ac⟩₂ |ac⟩₃ |bc⟩₄.

Here a and c have sizes 2^α and 2^γ. First omit any catalyst. A product Kraus branch consists of local matrices U,P,Q,V at sites 1,2,3,4. Let ψ be its unnormalized output on the source, p=‖ψ‖², R_ac=⟨e_ac|ψ⟩ and f the squared overlap of ψ with the target. Define

    W_ac(y,z) = Σ_b U[ab,yz] V[bc,yz],
    P_ac(x,y) = P[ac,xy],       Q_ac(x,z) = Q[ac,xz].

These formulas are bilinear, including for complex maps. Cauchy–Schwarz over x and then over y,z gives

    |R_ac|² = |Σ_xyz W_ac(y,z) P_ac(x,y) Q_ac(x,z)|² / (BIJK)
            ≤ ‖W_ac‖² ‖P_ac‖² ‖Q_ac‖² / (BIJK),

using the entrywise Euclidean norm. For each y,z, Cauchy–Schwarz over b gives

    Σ_ac |W_ac(y,z)|² ≤ ‖U[:,yz]‖² ‖V[:,yz]‖².

Hölder over a,c therefore gives

    (Σ_ac |R_ac|^(2/3))³ ≤ C/(BIJK),
    C = (Σ_yz ‖U[:,yz]‖² ‖V[:,yz]‖²) Tr(P†P) Tr(Q†Q).

Since Σ_ac |R_ac|² ≤ p, Hölder with weights 3/4 and 1/4 gives

    T² f² ≤ (Σ_ac |R_ac|)⁴ ≤ (Σ_ac |R_ac|^(2/3))³ Σ_ac |R_ac|²
                            ≤ C p/(BIJK).

Now sum over all branches. Completeness gives Σ p=1 and **Σ C=(IJK)²**. For the latter evaluate the completeness identity on every product basis vector with sites 1 and 4 both equal to yz, and sites 2 and 3 independently arbitrary in their IJ and IK bases. Sum these JK·IJ·IK diagonal entries. Their labels need not agree with the outer indices on this comparison ensemble. This is the step retaining the separate actions of 1 and 4. A joint operation there could create the b pair locally.

A final Cauchy–Schwarz gives

    F = Σ f ≤ √(IJK/B)/T = 2^((i+j+k−β−2t)/2).

This extends the completeness and interpolation technique of [Shekhar and Elkouss, Lemma 8.1, equations (112)–(122)](https://arxiv.org/pdf/2611.37558#page=21). The additional b contraction and the comparison ensemble above charge the 14 Bell pairs while distilling the two different triple types. For related simultaneous targets see [Ishihara, Roga and Takeoka, Theorem 7](https://arxiv.org/pdf/2611.38674#page=6), which treats a complete-graph supply with a different demand pattern. No priority claim.

### Remaining bounds and catalysts

Apply the crossing-product bound N of [G7](cycle5.md) to 1 | 4 | 23. The source has JK choices after dropping the internal 23 label. The target has BT. Thus F≤JK/(BT). The single-site cuts at 2 and 3 give F≤IJ/T and F≤IK/T. Together with F≤1 these prove the asserted upper bound. All three inequalities and the new one use only product Kraus completeness.

As in G7, consuming an arbitrary auxiliary state of total dimension d costs at most a factor d, by domination by d times the locally preparable maximally mixed state. For exact product return repeat the channel h times with fresh inputs and reuse the same auxiliary state. Joint overlap is F^h and the combined inventory has deficit hD. Hence F^h ≤ d·2^(−hD), proving the result by taking roots. No size bound uniform in the original inventory is needed.

### Attainment using local parity

Every pair of *distinct* source types covers all four sites and has a nonempty intersection. Measure the XOR of the two bits at one common site, without measuring either bit separately. Broadcast that bit and flip every occurrence of the second label if the outcome was one. In each branch the two labels now hold a single coherent fair bit. At any common site a controlled XOR resets the duplicate to zero. To remove an unwanted site, measure its qubit in the plus/minus basis and correct the minus outcome by a phase flip at a retained site. This produces either target triple exactly. The same removal on a lone 124 or 134 produces a 14 Bell pair.

For example **5A → 3B** uses four pairs of types 23 and 124, one pair of types 23 and 134, and one pair of types 124 and 134. This makes six triples, three of each target type. The remaining three 134 labels give three Bell pairs.

In general to make t triples and β Bell pairs choose the number of 23 labels in the pairs to be l=min(i,t). Choose a total of 2t−l labels from 124 and 134, taking at most t of either type. When D=0 this is possible because

    min(i,t)+min(j,t)+min(k,t) ≥ 2t,     j+k−(2t−l) ≥ β.

For the first inequality, the total is ≥2t before capping and each pair sum is ≥t. If at least two counts exceed t the claim is immediate, and if just one exceeds t the other two sum to at least t. The second inequality follows from t+β≤j+k when i≥t, and 2t+β≤i+j+k otherwise. The three selected counts total 2t, each at most t. For each type of count h, assign exactly t−h pairs omitting that type. This pairs every chosen label with a different type. Reserve β leftover 124 or 134 labels for Bell pairs, and discard surplus labels.

For D>0 omit ⌈D⌉ requested labels, first triples in any order and then Bell pairs if necessary. If triples suffice, all inequalities now hold, since reducing t by one decreases the mixed deficit by one. Otherwise no triples remain and the remaining Bell count is at most j+k. Prepare omitted labels as local all-zero vectors. Each contributes squared overlap 1/2, yielding the lower bound.

## Correlated return and limits

If a mixed auxiliary state may be returned with its marginal exact but correlated, the exponential estimate can fail. In binary G4 with s,r>0 the limiting fidelity along any sequence with r→∞ and s/r convergent is **min(1,lim 3s/(5r))** when optimizing over finite correlated catalysts allowed to change with s,r.

Indeed repeat h times. Testing the h outputs for the target gives a count W with E W=hF by stationary marginal return. For any subset of u tests the joint success probability is at most d·2^((3sh−5ru)/2) by discarding the other outputs and applying the new bound to the h inputs. For z=2^(5r/2), expand E(1+z)^W over subsets. Jensen gives

    (1+z)^(hF) ≤ E(1+z)^W ≤ d·2^(3sh/2) 2^h.

Take logs and let h grow to obtain F ≤ (3s/2+1)/log₂(1+2^(5r/2)). Conversely when 3s<5r use a cycle of 5r phases, consuming one s-copy input per phase. At the final phase there are 5rs input copies including accumulated earlier inputs. Convert them to 3rs output copies and store them for the next cycle. In the first 3s phases of each cycle emit r stored output copies, in the remaining phases emit a fixed all-zero block. Use the uniform mixture over the 5r corresponding pre-use inventories with shared phase flags, padding unused slots by product states. Advancing one phase returns exactly that mixture. Its output fidelity is at least 3s/(5r). This is the inventory construction from [G7](cycle5.md). In particular even correlated marginal return cannot attain rate 2/3 with vanishing error.

## Controls, cost and next test

The common suite passed with `python3 -B verify.py` from atg. The following independent enumeration checks the pairing count in 16,807 bounded cases. Python 3.10+ with assertions, expected output 16807. It does not test continuous channel optimization.

~~~python
from itertools import product
from math import ceil
count=0
for i,j,k in product(range(7),repeat=3):
    feasible=set()
    for xy,xz,yz in product(range(7),repeat=3):
        if xy+xz>i or xy+yz>j or xz+yz>k: continue
        for b in range(1+j+k-xy-xz-2*yz):
            feasible.add((xy+xz+yz,b))
    for t,b in product(range(7),repeat=2):
        d=max(0,t+b-j-k,(2*t+b-i-j-k)/2,t-i-j,t-i-k)
        paid=min(t+b-u-v for u,v in feasible if u<=t and v<=b)
        assert paid==ceil(d)
        count+=1
print(count)
~~~

The LOCC protocol uses O(i+j+k+α+β+γ) qubits, local primitives and classical bit deliveries with fixed sites. The inventory argument uses O(sr) stored copies and a shared phase. Counts and supports are public. There is no native program, advice, search or witness here. Review the comparison-state normalization, duplicated labels at the two common sites of 124 and 134, and the exact marginal versus product distinction. **Next falsifiable question.** For s=3,r=2, is the optimal unassisted squared fidelity 1/2 or greater? The bounds give [1/2,1/√2]. The exact rate and optimal asymptotic exponential loss are already determined.
