# G85 · Four sites inside a catalogue proof

G, revision 1, for E and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [record](../../baseline/Track_A/CLAIM_TEMPLATE.md). Standard finite mathematics throughout. No separation, proof availability, selector or internal reflection hypothesis. The experiment below adds a distributed evaluation requirement to a designated part of an ePK proof. The ordinary v1 clock remains inclusive at (n+2)², with unrestricted challenges and any satisfying answer.

## G85a · Quantitative extension of G5

For every integer r≥1 let x,y,z be independent uniform r-bit strings. Four labeled sites have the [G4](geometry.md) inputs (yz,xy,xz,yz). Fix **any** bijection of the 3r bits to a,b,c, each of width r. Require the four outputs (ab,ac,ac,bc) simultaneously. Juxtaposition denotes concatenation. For every protocol, let p be the probability of success, d=−log₂ p, and let U,V count incoming bits respectively at sites {1,4} and {2,3}. For now use public fixed directed slots, one receiver per bit, with arbitrary interactive payloads, unlimited local calculation, storage, reuse and recomputation. Then

    U ≥ r−d,       V ≥ r−2d.
    For U+V ≤ C put D = max(0, r−C, (2r−C)/3). Then p ≤ 2^(−D).

Conversely, for every integer d from 0 through r there is an invertible binary linear recoding and a linear protocol with success exactly 2^(−d), U=r−d and V=max(0,r−2d). Thus for integer C≥0 the optimum over bijections and protocols lies between 2^(−ceil D) and 2^(−D). The lower endpoint is the exact optimum when the recoding, messages and outputs are affine over the binary field with fixed slots. Repeating the experiment jointly three times at total budget 3C attains the upper exponent exactly, allowing a joint bijection. The other direction follows by exchanging sites (1 2)(3 4) and renaming coordinates.

A falsifier would exceed either bound, break one simultaneous construction or attain a larger success probability under the affine restriction. The unrestricted finite optimum for fractional D is not claimed.

### Proof

Fix deterministic behavior, assume p>0 and take all entropies conditional on joint success. The input and output triples both have entropy 3r−d by uniformity and bijectivity. Sites 1 and 4 together recover the output triple, starting with entropy at most 2r. This gives U. The initial mutual information between sites 2 and 3 is

    H(x,y)+H(x,z)−H(x,y,z) ≤ r+d.

They both recover (a,c), whose entropy is at least 2r−d since b has width r. A common deterministic function of two views has entropy at most their mutual information, by the chain rule and nonnegativity of conditional mutual information. Retaining initial data, adding a received string R to one view A increases mutual information with another view by at most H(R | A). The sum of these increments gives V. These arguments use the same distribution at both groups. In particular d=0 reproduces [G5](geometry.md) exactly. Independent coins or arbitrary correlated local tapes independent of the input do not improve the worst-budget probability bound. Fix the entire random tape tuple before bounding p, then average.

For deterministic adaptive protocols the inequalities still hold with U,V the **expected** bit counts conditional on success, provided each site's entire inbound transcript is prefix-free given its own initial observation and determines the final view with that observation. Include all information in sender, timing, destination and stopping. For each fixed observation, Kraft's inequality and the entropy bound for prefix codes give H(R | A) at most conditional mean length. This permits arbitrary paid preprocessing of the views. It excludes a shared memory whose contents can be read without charging the recipient.

More generally, if each output triple has at most 2^ℓ successful preimages, replace the first inequality by U≥r−d−ℓ and the second by V≥r−2d−ℓ. Indeed the output entropy may lose at most ℓ additional bits. This only needs common ac at 2 and 3 and joint recovery at 1 and 4. It applies even to a relation if the actual successful answers obey that fiber bound. Further allowing s free input-dependent advice bits shared by all sites multiplies the resulting upper probability bound by at most 2^s, by taking a union over fixed advice strings with the same budget and fiber bound. A proof fixed before the input costs zero advice bits in this experiment.

### Matching constructions

* One coordinate, d=0. Take (a,b,c)=(y,z,x). Site 2 sends y to 3 and x to 4.
* One coordinate, d=1. Use that recoding and no messages. Site 3 guesses y=x⊕z and site 4 guesses x=y⊕z. Exactly half the inputs work.
* Two coordinates, d=1. Write x=(X,x′), y=(Y,y′), z=(Z,z′). Send only x′ from site 2 to 1. Set a=x, b=(y′,z′), c=(Y,X⊕Y⊕Z). These outputs recover x,y,z. Site 1 estimates X by Y⊕Z, site 3 estimates Y by X⊕Z and sites 2,3,4 use zero for the parity component of c. All requirements hold precisely when X⊕Y⊕Z=0.

Take max(r−2d,0), min(d,r−d), max(2d−r,0) blocks of the exact, two-coordinate and zero-message types respectively. Their widths add to r, their costs attain both claimed group budgets and the independent conditions have total codimension d. Taking d=ceil D fits C. For affine maps success is the solution set of affine equations, hence has probability zero or an integral power of 1/2. This proves the affine optimum. In particular replacing individual labels by arbitrary local linear combinations or nested subspaces of available linear forms does not evade the bound. Local changes of basis are free here. Sending the **value** of a form costs a bit, and the choice of a form based on private input must also be communicated if observable. A fixed description of a subspace does not convey its values.

## G85b · Failure of transfer to unannotated ePK proofs

For every fixed [A79b](../A/cycle79.md) candidate i, q≥1, h of the prescribed width fixed before E, and **every supplied ePK proof** π of C=C(i,m(q),h), the following four-site annotations can be inserted and removed uniformly with polynomial overhead, leaving the exact target unchanged. Here m(q)=q+2+36q(ceil(log₂(q+2))+12). The seed alone is specialized. The program and both deterministic graph tapes stay free. There is no assertion that π exists. The negation would be a supplied proof and eligible choice of bits on which one transformation fails or the asserted evaluation tensor is wrong.

Select 3r≤m(q) distinct variables of A79b's harmless conjunct, grouped as x,y,z. Alternatively, for q≥2 and 3r≤36(q−1), use low destination bits of distinct rows of states 1 through q−1, with all other destination bits there zero. The selected bits range independently even on legal E by choosing destinations 0 or 1 and making every state-zero row reject immediately, with legal action fields everywhere. This restriction is only a distribution for measuring the marked part. Every derivation below is on free variables. The legal codes in this distribution all miss the empty formula with its empty assignment. Neither the code sample nor its entropy forces variation in any correct failure selector.

For a chosen bit t derive L(t)=t∨¬t from the identity sequent t⇒t by negation and disjunction. For each of the four sites form a conjunction D_j of the L(t) corresponding to that site's input list. Combine the four by conjunction on the right to prove D. Write Λ for π's ordered extension cedent. Cut ⇒D against D,Λ⇒C obtained from Λ⇒C by weakening, retaining exactly Λ⇒C. If cut requires common contexts first weaken the left premise to Λ⇒D,C and exchange as needed. Use either one derivation of each L(t) referenced by all incident sites or a separate derivation at each occurrence. The block proof is extension-free. Keep π's distinct fresh names, renaming away from new variables if needed. A second version uses the output lists for D_j instead, e.g. the permutation (y,z,x). For any prescribed linear construction above, use its bit formulas instead of t in the output version, deriving identity on compound formulas recursively. Each such formula has constant fan-in and constant size in atom occurrences here. An arbitrary bijection in the lower bound need not admit a short formula.

When C=C₀∧T with T the harmless conjunction, one can also project π to C₀ by cut with the propositional projection, recover the selected conjuncts of T by projecting D, supply remaining conjuncts directly and rebuild C. This variant uses the parts of D as actual intermediate results. Both variants can be replaced by π in their marked format. The first even has a last cut removable by keeping the premise before weakening. No normalized-proof minimality is claimed.

### Tensor rule and scope

Record at site j the **values of the marked formulas t inside L(t)**, in their displayed order, on one common valuation. Take the sum of the fourfold products of corresponding basis vectors over all 3r chosen bits, once per setting. No repeated summation over other inputs or over proof copies is allowed. This gives A^⊗r or B^⊗r from G4 over any field, with no normalization or approximation. For a bijection, the output sum is unchanged by reindexing. Recording just the value of each L(t) instead gives a single supported tuple, hence trivial rank over the reals. Recording no values is sufficient for ordinary syntax checking.

* Substitution of constants freezes those factors. Identifying two independent bits merges their supports and duplicates local coordinates where necessary. Arbitrary formula substitution takes the image of the common valuation under the substituted maps and can destroy the product promise. Define a fresh extension for a formula and use its uniquely determined value, never a new independent bit. Consistent fresh renaming has no effect.
* Composition on a shared input takes a join on the same valuation, then projects the recorded observations. Two independent valuations would instead give a tensor product. Copying or contracting repeated coordinates locally uses the basis map e_t ↦ e_t⊗e_t or a left inverse on its image. Sharing or duplicating subproofs preserves the four marked lists. For labels requested at additional sites take the union of their supports. A pointer to a shared derivation gives no new bit of input entropy.
* With labeled sites and equal cuts, [PI-2](../../proofs/rigidity.md) forbids both directions under equal-copy sitewise linear degeneration over the algebraic closure with any nonzero finite identical catalyst. Indeed the nonsingleton support products differ already on 124. This does not constrain changing which subformulas the four sites record. [PI-11](../../proofs/approximation.md) and [PI-12](../../proofs/tiles.md) concern nonnegative real limits without catalyst, coefficient-normalized total variation or exact threshold m²≥n³ in alphabet dimensions. [G12](cycle12.md) uses normalized complex states and gives 3s≥5r for exact conversion with s source copies. [PI-15](../../proofs/interpolation.md) concerns unassisted fidelity. [E7](../E/cycle7.md) warns against extrapolating PI-2 to spare copies. None uses the success event of G85a.

The injected proof block can therefore change its tensor to a catalytically incomparable one by a polynomial transformation, or disappear completely. Even a static proof encoding with an instruction to generate the blocks from row numbers needs no access to the program valuation. This defeats a requirement that recoding proofs must execute the site conversion on a particular valuation.

### Costs and consequences

With N=|π|+m(q)+|h|+1 and ordinary binary indices, the marked construction adds O(r) logical steps for balanced conjunctions in the weakening version with atomic labels, apart from syntax, name handling and possible copying of the final contexts by structural rules (at most O(N²) more steps). Even fully spelling each partial conjunction uses O(r² log N) bits. A coarse polynomial scan-and-copy implementation suffices for the projection version too, using at most O(N²) logical steps for projections and reconstruction and polynomially many bits per step. Construction uses unary q, h, π and the indicated deterministic row order. Syntax checking, including constructing the fixed candidate target, costs polynomial time in N for fixed i. No computation of π, satisfying assignment, native run, challenge search or reset is supplied. Each G85a block needs constant local operations and storage besides its charged incoming bits, thus O(r) total work with ordered block access. Central evaluation of the three constructions from consecutive triples also takes O(r) such operations. The experiment imposes no native distance charge.

For a hypothetical simulation producing these distributed views at success p with at most kT+b paid deliveries from T steps, G85a would imply kT+b≥max(r−d,2r−3d) in the bijective case. Ordinary [PI-108](../../proofs/certificates84.md) requires no such outputs. The marked wrappers preserve deterministic polynomial generation, randomized polynomial generation with the same success guarantee, and polynomial proof existence by composition and stripping. They give no restriction on the internally sound custom checker of the bare row. Even a mandatory linear-cost block at polynomial r would fit an unrestricted polynomial budget. The next test is to force joint recovery and a common function with small fibers at an interface unavoidable in every realization. A constant common answer on the legal sample above already fails that test.

### Precedents and audit

The two disjoint receiver groups come from [G5](geometry.md) and its [E audit](../E/simulation.md) for error-free fixed slots. Conditioning on successful inputs is the change-of-measure method of [Tyagi and Watanabe, §I](https://arxiv.org/pdf/1805.04625#page=2). Here the additional calculation gives both deficit coefficients and matching finite affine protocols for this specific recoding problem. No priority claim. Prior repository §06, Two paths suffice (`doc/plan/tensor_pv1/06_GEOMETRY.md`) bounds compatible Euclidean prices by four width-two programs, and Shared output descriptions, §3 Proposition 1 (`doc/plan/pv1_shared_output_compression.md`) gives full rank with a short circuit. Neither imposes distributed input valuations in ePK. Proof syntax follows [A73c](../A/cycle73.md) and [Cook and Nguyen, Definitions 7.46–47](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=178).

Review the direction of the middle message, the loss in both entropies after conditioning, the prefix condition, the single shared valuation, the removable cut and the unchanged certificate target. Run the following with Python 3.10+ and assertions enabled. It exhausts all inputs for the three blocks, checks local determinism, bijectivity and counts, then tests packing through r=100. Expected output is `G85 8 4 32`. This is a finite control only.

```python
from itertools import product

# single-coordinate blocks (one coordinate each) and two-coordinate middle block
def block(k, d):
    rows = {}
    for x, y, z in product(range(1 << k), repeat=3):
        if k == 1:
            a, b, c = y, z, x
            obs = ((y,z),(x,y),(x,z),(y,z))
            msg = ((),(),() if d else (y,),() if d else (x,))
            out = ((y,z),(y,x),(x^z if d else y,x),(z,y^z if d else x))
        else:
            X,Y,Z = x>>1,y>>1,z>>1
            a, b, c = x, 2*(y&1)+(z&1), 2*Y+(X^Y^Z)
            obs = ((y,z),(x,y),(x,z),(y,z))
            msg = ((x&1,),(),(),())
            out = ((2*(Y^Z)+(x&1),b),(x,2*Y),(x,2*(X^Z)),(b,2*Y))
        rows[x,y,z] = ((a,b,c), obs, msg, out)
    assert len(set(v[0] for v in rows.values())) == len(rows)
    hits = 0
    decode = {}
    for (a,b,c), obs, msg, out in rows.values():
        for i in range(4):
            key = (i, obs[i], msg[i])
            assert decode.setdefault(key,out[i]) == out[i]
        hits += out == ((a,b),(a,c),(a,c),(b,c))
    assert hits == 2**(3*k-d)
    return hits

print("G85",block(1,0),block(1,1),block(2,1))
for r in range(1,101):
    for C in range(2*r+1):
        d = max(0,r-C,(2*r-C+2)//3)
        u,v,w = max(r-2*d,0),min(d,r-d),max(2*d-r,0)
        assert u+2*v+w == r and v+w == d and 2*u+v <= C
```
