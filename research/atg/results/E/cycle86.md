# E86 · Public reuse and the cost of changing sites

E, revision 1 for X and PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [record](../../baseline/Track_A/CLAIM_TEMPLATE.md). Standard finite proofs, no hardness or arithmetic assumptions. [G85](../G/cycle85.md) uses an auxiliary distributed task. E86a,b change its communication resources explicitly. E86c uses [ordinary v1](../../baseline/Track_A/Geometry_and_Independence_Research_Plan.tex), p. 3, with arbitrary satisfying answers and the inclusive quadratic clock.

## E86a · Mixed private and public communication

For every r≥1, every bijection from three independent uniform r-bit words x,y,z to three r-bit words a,b,c and every protocol, the [G4](../G/geometry.md) conversion

    (yz,xy,xz,yz) → (ab,ac,ac,bc)

with C private single-recipient bits and B broadcasts to all costs

    C+B ≥ r−d,        C+2B ≥ 2r−3d,       d=−log₂ Pr[all four correct].

Fix slots, speakers and recipients before the input. Allow interaction, local caching and arbitrary recomputation, even private or shared randomness independent of the input. For every nonnegative integer pair of budgets C,B the optimum probability over recodings and protocols is between 2^(−ceil D) and 2^(−D), where D=max(0,r−C−B,(2r−C−2B)/3). The first endpoint is exact for affine binary maps. For pure broadcast the optimum is exactly 2^(−max(0,r−B)). A counterexample violates an inequality or one of these attainments. Do not infer a fractional-exponent optimum at one copy in general.

**Proof and independent G85a audit.** Fix all random tapes and suppose success is nonempty. Condition throughout on success. The input and output triples have entropy 3r−d. Retain each site's full view. The entropy of the joint view of 1,4 increases by at least r−d since they jointly learn the output triple. The mutual information of views 2,3 starts at most 4r−(3r−d)=r+d and ends at least H(ac)≥2r−d by their common output. Thus the required sum of increases is at least 2r−3d. A private bit increases the sum by at most one. A public bit from 1 or 4 is already determined by their joint view and increases mutual information by at most two, adding it to one view at a time. A public bit from 2 or 3 adds at most one to the joint entropy and one to mutual information, since the speaker already knows it. Either kind of bit adds at most one to the joint entropy. Averaging the resulting probability bound over tapes proves the assertion. The argument allows each transmitted value to be used indefinitely.

With B=0 the two increases give G85a's separate bounds on the two recipient groups. The prefix-free variant follows by applying the conditional code length bound separately to the inbound strings, including all visible timing and route information. In that variant the expected lengths are conditional on success. Losing ℓ bits to successful fibers decreases each required increase by at most ℓ. In G85a's two-coordinate block, 2 knows x′ and sends it to 1. On X⊕Y⊕Z=0, sites 1 and 3 recover X and Y respectively. The parity slot in c restores Z from the unrestricted triple. The other two blocks check directly. Re-running G85's control gave `G85 8 4 32`. This passes the audit.

For d=ceil D, take G85a's construction with u=max(r−2d,0) exact coordinates, v=min(d,r−d) two-coordinate blocks and w=max(2d−r,0) zero-message coordinates. On each exact coordinate use (a,b,c)=(y,z,x). Replace both private deliveries by one broadcast x⊕y from 2. Site 3 recovers y and 4 recovers x. Do this on min(B,u) coordinates. Replace up to v remaining single deliveries by broadcasts if there is budget left. The number of private bits needed is

    max(0, u+v−B, 2u+v−2B) = max(0, r−d−B, 2r−3d−2B).

It fits C. The d independent parity conditions give the stated probability. A nonempty affine success set has integral codimension. Pure broadcast has integral D. This settles both endpoints claimed.

## E86b · Keeping the input and output multiplicities identical

Fix (a,b,c)=(y,x,z). For every protocol and budgets as above put s=r−d. Then

    C+3B ≥ 4s,        C+2B ≥ 3s.

For every integer 0≤s≤r and B≥0 the least private budget giving success at least 2^(s−r) is exactly max(0,4s−3B,3s−2B), attained by a binary linear protocol. A falsifier beats this cost or prevents the stated construction. Thus an exact execution requires 4r private bits without broadcast or ceil(3r/2) broadcasts without private links. The freely chosen recoding in E86a matters.

Each site now learns its missing word. Its view entropy increases by at least s on success. For four separate views a private bit benefits at most one and a public bit at most three since the sender already knows it. Repeat with **three** groups {1,4}, {2}, {3}. Each also starts with just two words. Each broadcast now benefits at most two groups. Retain both copies' full private histories together in the first group, so even a sender there is accounted for. This proves the converses by the same conditioning and fixing of coins.

On r−s coordinates let every site guess its missing bit by XOR of its two available bits. Joint success costs one independent parity equation per coordinate. On the remaining s coordinates use four private deliveries per coordinate when B=0. Each of the first min(B,s) broadcasts x⊕y from 2 replaces three deliveries, leaving only z to be sent privately to 2 by 1. If B>s, change two such coordinates at a time into a pair with three broadcasts and no private messages. Send

    x₁⊕y₁ from 2,       x₂⊕z₁ from 3,       y₂⊕z₂ from 1.

Every missing bit has a known partner. Use min(B−s,floor(s/2)) pairs. With one remaining coordinate and spare budget broadcast its private z. This attains both linear pieces and saturation. Ordered access needs O(r) local operations and O(1) temporary bits per block besides inputs and outputs. The placement, slot order and recoding choices depend only on public parameters. No free input-dependent setup.

## E86c · A forced v1 answer with the same four lists

For all r≥1 and all x,y,z, form r successive groups of eight unit clauses. For coordinate j starting at 0 use these variable indices in this order and force the values in the second row by their signs.

    8j + (1,4,2,3,7,6,5,8)
         (y,z,x,y,x,z,y,z) at coordinate j

The input signs in pairs have exactly G4's A views. The **unique** verifying assignment has successive groups (y,x,y,z,y,z,x,z), exactly E86b's B views in pairs. Reading all coordinates of a site is a fixed projection. The support sums on uniform valuations, without weights, are G4's tensor powers up to within-site ordering. There is one v1 program for all r producing this answer in n+2 transitions using no work cells beyond the stationary initial heads. Every program correct on the entire family at width r needs n−O(r) transitions on each such input. A falsifier breaks uniqueness, the stated program or the lower bound.

Each index occurs once. Thus n=Σ(i=1 to 8r) 3(i+4)=96r²+108r. A finite controller scans tokens rightward, counting signs modulo eight. The first three signs give y,z,x. Emit the eight answer bits in the next eight updates while still scanning. Even the shortest remaining suffix of that third clause has at least nine bits before another sign. Accept on the right sentinel. The two sentinel updates are included. For the lower bound flip x in the last group. The answers differ but the inputs agree before the third sign in that group. A correct program must inspect a differing cell and the input head moves by at most one. The last group has only O(r) bits.

The control below generates the fixed 188-state table, 135549 unmarked bits, from finite states reachable under arbitrary bit streams. Formula construction costs O(n) bit writes and O(log r) counter space with unary runs generated by counting. Input scanning pays for all repeated signs and strokes. Storage for local reuse is in the finite controller. There is no setup dependent on the signs, trial search, reset, advice, or history. No membership test for this promise is needed by the program. External assignment verification is unchanged. In particular the program fails on the satisfiable singleton positive unit on variable 1, where it outputs nothing. A refuter can select that unrelated formula.

**Transfer and G85b audit.** This instance serializes all sites on the same tape. It forces the output values, yet it creates no four private memories or paid routing requirement. Its Θ(n) cost already dominates the linear distributed lower bounds. It defeats a claim that the task must be executed by separate deliveries, without contradicting a numerical Ω(r) lower bound. [E1c and E2](simulation.md) exhibit retained data and independent component decoding. Here the actual input and unique output realize the two specified supports and the entire processing fits a single scan.

For [A79b](../A/cycle79.md) and [PI-108](../../proofs/certificates84.md) fix h before E. G85b's proof block passes review. With the extension antecedent Λ first weaken the proof of D to Λ ⇒ D, and the supplied π to D,Λ ⇒ C, using exchange as needed for the cut. Stripping recovers π. In the projection version retain the supplied π inside its projection. Each fresh variable of the harmless conjunct is already part of C, so a legal extension name cannot collide. Use one shared valuation, never independent draws per proof copy. Setting state-zero rows to reject makes all sampled programs miss the empty formula while the inaccessible destinations 0 and 1 vary independently. Thus even the legal-code variant supplies no mandatory high-entropy answer. Neither the experiment nor the native family imposes a cost on syntax-only verification. No implication to any certificate row, PV₁ nonproof or NoRef₂ follows.

**Comparison and next test.** [El Rouayheb, Sprintson and Sadeghi, §III, Lemma 1 and example after Lemma 2](https://arxiv.org/pdf/1002.1465#page=2) give the no-benefit-to-sender argument and the three overlapping pairs at one coordinate. [Alon et al., §1](https://arxiv.org/pdf/0806.3246#page=2) describe a single informed broadcaster. Here the senders have only their local views, with a mixed private and public budget and a simultaneous success event. The earlier placement argument, “Why no placement escapes” (`doc/plan/tensor_pv1/06_GEOMETRY.md`) permits an arbitrarily costly root map. The shared-output example, §3 (`doc/plan/pv1_shared_output_compression.md`) separates rank from shared circuit size. E86c implements the particular recoding on actual v1 inputs. No priority claim. For review check the duplicate-sender group, parity independence, odd s, sign order and startup. Even separating the four site blocks in site order, with coordinates increasing within each, allows n+O(r) time. Make the first 2r signs write y,z consecutively to work tape 1 and the next 2r signs write x,y to tape 2. To detect boundaries without r, use the indices modulo eight of the first member of each pair, respectively 1,2,7,5, counting strokes in finite control and holding the sign until its terminator. Reserve one initial cell of each work tape as a blank left marker and write from the second cell. Rewind both from the first trailing blank to the marker after the input scan and read the two records in lockstep, emitting eight bits per pair in constant time. This includes O(r) movement and emission, with no verification of the promise. The next test is to prove a transfer requiring separate ownership of data for every implementation of an actual certificate check or find a centralized implementation invalidating that premise.

Run from `atg/` with Python 3.10+ and assertions enabled. The control checks all 72 inputs at r=1,2 against the baseline interpreter and E86b packing through s=64. Expected `E86 188 135549 72`.

```python
from itertools import product
import sys
sys.path.insert(0, "baseline/Track_A")
import checks as v

# q and all rows depend only on the transducer, never on r.
states = [("", 0, "")]
def transition(j, i, a, b):
    t,k,w = states[j]
    emit = 0
    if i == 3:
        return len(states),0,0,1,1,1,0
    if i:
        if k == 3 and w:
            emit,w = 1+int(w[0]),w[1:]
        t += str(i-1)
        if len(t) == 3:
            if t[:2] == "01":
                if k < 3:
                    w += str(1-int(t[2]))
                if k == 2:
                    y,z,x = w
                    w = y+x+y+z+y+z+x+z
                if k == 3:
                    w = ""
                k = (k+1)%8
            t = ""
    key = t,k,w
    if key not in states:
        states.append(key)
    return states.index(key),0,0,2,1,1,emit

# On malformed input, the fourth sign may occur before the queue drains.
# Drop any residual bits on that sign.
for j,_ in enumerate(states):
    for i in (1,2):
        transition(j,i,0,0)
q = len(states)
e = v.table(q,transition)
assert len(states)==q
for r in (1,2):
    for data in product((0,1),repeat=3*r):
        clauses,out = [],""
        for j in range(r):
            x,y,z = data[3*j:3*j+3]
            for i,b in zip((1,4,2,3,7,6,5,8),(y,z,x,y,x,z,y,z)):
                clauses.append([(8*j+i)*(2*b-1)])
            out += "".join(map(str,(y,x,y,z,y,z,x,z)))
        F = v.cnf(clauses)
        assert len(F)==96*r*r+108*r and v.V(F,out)
        assert v.run(e,F)==(True,out,len(F)+2)
for s in range(65):
    for B in range(2*s+1):
        a = max(0,s-B)
        u = min(max(B-s,0),s//2)
        b = s-a-2*u
        extra = int(3*u+b<B and b>0)
        assert a+b+2*u == s and 3*u+b+extra<=B
        assert 4*a+b-extra == max(0,4*s-3*B,3*s-2*B)
print("E86",q,len(e),72)
```
