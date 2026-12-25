# R86 · Binary implications on the actual challenge

Cycle 86, R, revision 1 for PI and E review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [record](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1 §01](../../Geometry_and_Independence.tex). External finite mathematics. No separation, oracle, advice, provability or length hypothesis. Original valid program length m=q+1+36q(⌈log₂(q+2)⌉+12), inclusive (n+2)² native deadline. The selector sees the full table. Its pair 1ⁿ0Fa requires the exact maximum-index length, and the native program may return any verifying answer.

## R86a · A necessary residual on every selected failure

For every sufficiently large q, every table of [R12a](cycle12.md) with any permitted menu and payload, and **every** verified failure (F,a) on that table, the following deterministic quotient of F leaves a clause of width at least three. This includes actual calls in [R67b](cycle67.md) and [E80b](../E/cycle80.md), independently of the responder, its polynomial degree or the selected scale. Negation gives unbounded q with some legal table parameters and a verified failure reducing to binary clauses only.

Retain all d distinct occurring names as the initial variable list in increasing order, even when a name loses its last incidence. Remove duplicate literals and tautologies and flag any empty clause as failure of this trial. At each round make the directed graph on both literals of each current name. Every binary clause u∨v gives ¬u→v and ¬v→u, treating a unit as u=v. Compute reflexive transitive closure R. An implication path forces truth at its head given truth at its tail. Every path reverses on complementing literals.

* Merge mutually reachable literals. A component containing a complementary pair rejects. Components come in opposite pairs. Set the component of u false if u reaches ¬u, setting its opposite true. For each remaining pair retain its least underlying name with the original positive orientation. Each old name is now a constant or a signed representative.
* If the name count drops, substitute in **all** clauses. Drop satisfied clauses, false constants, repetitions and tautologies. Update the reconstruction map from original names by composition, then repeat. Keep unused representatives. If there is no drop, stop. A wide clause still present ends this trial without claiming a solution.

Every satisfying assignment respects all these constraints. Every satisfying assignment of the smaller formula lifts by substitution, because every deleted clause is true under the substitution and each retained clause evaluates as its image. This inductively treats the entire relation. Representatives can be read from their original coordinates. For any split of the original answer into sites, an unforced representative is copied to precisely the sites containing its aliases, with local sign changes. Retained clauses can correlate different representatives. Their independence is not presumed. Zero-fill unused original gaps only at final emission.

On a binary terminal take the components in increasing order of predecessor count, counting reachable predecessors among all literal vertices, breaking ties by least literal. Along a strict component edge the predecessor set strictly grows. Set the later component in each complementary pair true. If u→v had u true and v false then, in this order, ¬u<u≤v<¬v≤¬u, impossible. This also handles isolated names. An empty conjunction needs no graph if d=0. Lift the answer and check it against the original input. No supplied assignment enters the calculation.

### Sequential cost and replay

Write ω=log₂7. Unary lengths imply 3d(d+1)/2≤n. For one round use

    O((n + (d+1)^ω) polylog(n+2))

fixed multitape transitions. Parse once with binary counters. Sort, group and merge by name or clause index to substitute, simplify, compose maps, recover component minima, count predecessors and restore gaps. There are O(n+1) records of logarithmic width including the dense graph. A stable binary radix pass separates onto two tapes and concatenates in linear record length. Key lengths and all ordinary arithmetic here cost at most polylogarithmic factors. Detect complements by grouping on unsigned name within each clause.

Pad the Boolean matrix of dimension ≤2d to a power of two D with D=O(d+1). Include the identity. Square ⌈log₂ D⌉ times, taking nonzero entries to one **after each square**. Use the ring modulo a power of two strictly greater than D, for example 2D. Each final dot product counts at most D before thresholding, so modular cancellation cannot erase a positive count. Doubling path length reaches every reachable pair. For each square use [Strassen, §1, pp. 354–355](https://courses.grainger.illinois.edu/cs357/su2013/Honors/Strassen.pdf#page=1). The seven-product block identities use only ring operations. At depth j write records keyed by recursion path and matrix position. Produce each child sum by constant replication, sorting and addition or subtraction, then combine returned products by the reverse passes. At most O(7^j(D/2^j)²) entries occur on level j. Summing the geometric progression gives O(D^ω) up to logarithmic factors for time and storage, including tape movement and resets. No matrix cell is accessed by a free jump.

There are at most d+1 rounds. The resulting fixed port-free emitter receives F and uses no message (s=0). It restores and verifies an answer and writes the [PI-10](../../proofs/replay.md) frame in additional O(n polylog(n+2)) steps. Total time and a space upper bound are

    T=O((n+2)^((1+ω)/2) polylog(n+2)),     (1+ω)/2 < 1.904.

The trie forces n>⌊log₂(q)/4⌋. Thus (n+T)log₂(n+T+2)=o(n²/(log n log log n)), contrary to R12a for a successful trial. Its interpreter already charges simulation, every reset, verification and final output. This is one fixed emitter per construction. No step pools budgets over different programs or uses an external history. The compiler's setup is polynomial in m and the authorized menu construction. This result has no upper bound on n in terms of m.

## R86b · Two incomparable entire answer tensors resolved in one scan

For each r≥1 there are two same-length v1 words with N=24r distinct consecutive names and n=15N(N+7) bits. Both have exactly 2^(3r) answers. Their four-site answer tensors have the same flattening ranks at every cut but admit no equal-copy catalytic degeneration in either direction. One fixed 70-state table answers either word and all the masks below in n+2 native transitions. For r=M=2^U these words exceed the **initial degree budget** of E80b even after substituting the first p=⌈M/U⌉ names of any satisfying answer, for large U. A bad cardinality, differing cut rank, prohibited conversion, failed scan or small initial degree charge falsifies this particular construction.

Use the two systems of [G4](../G/geometry.md), independently r times. Their site lists are (yz,xy,xz,yz) and (ab,ac,ac,bc). Replace each local label occurrence by three consecutive distinct names. Use site order, then copy order, then displayed order. A label class now contains six or nine names. For arbitrary bits b_i put L_i=x_i⊕b_i, as a signed literal. For each i in increasing order emit five clauses

    ¬L_i ∨ L_j,    j the first through fifth successors of i cyclically within its class.

Successor one alone forces the common literal value around the cycle. Conversely any common value works. Independent label values give exactly all answers, with no gaps. Every name occurs five times on each side. Each clause has 6+i+j tokens, giving the asserted bit count.

Over any field sum one product of four basis vectors per verifying answer, using each site's complete local assignment as index. There is no normalization or error. This is G4 to power r followed by injective local basis relabeling with repetitions and flips. These maps have linear left inverses on their images, extended by zero. The cut log ranks are 2r for singleton cuts and 14|23, and 3r for the other balanced cuts. The products on support 124 differ. Composing hypothetical conversions with the injections and projections contradicts [PI-2](../../proofs/rigidity.md) over the algebraic closure, for any positive equal copy count and any unchanged nonzero finite catalyst. Changing the sites is outside that argument.

The scanner counts sign tokens modulo ten, initially zero. At residue zero emit one for 010 and zero for 011, the bit b_i read from ¬L_i. Increment at every sign, ignoring all other tokens. Seven partial prefixes of three-bit tokens per residue suffice. Start by moving right from the left sentinel, consume one bit per step and accept on the right sentinel. Leave both work heads fixed on blanks. Complete all other rows legally and pad by unreachable states as needed. No schedule, r, mask, class membership or proof annotation must be retrieved. The answer sets all L_i false.

After p substitutions at most p classes have been touched, hence at least N−9p names remain in untouched classes. Their distinct binary clauses have no pure names, duplicates, units, opposite degree-two eliminations or forced binary pairs. Each such name retains degree ten, worth one bit under E80b, so the initial μ exceeds M. The same obstruction applies to the initial degree costs of [R73a](cycle73.md) and [R79a](cycle79.md). This rules out necessity of that **sufficient** charge for recovery. It says nothing about failure of other trials or about the actual number of bits consumed along an interval path.

For actual selected pairs take valid q-state tables rejecting immediately in state zero, with arbitrary legal unreachable rows. A uniform FP responder on their full codes chooses either construction with r=M or any fixed positive integer power of M, alternating masks and the displayed scanner answer. It can ignore the rows after reading q. Construction takes O(n polylog(n+2)+m) via constant-size per-class lists, sorted joins and unary emission. These are verified failures on this restricted family. On the replay tables R86a excludes **every** such selection for large q. This control distinguishes a genuine failure on one family from an unrestricted refuter or an actual overflow in the R67 experiment.

## Precedents, review and next decision

Binary implication components are classical, see [Aspvall, Plass and Tarjan, pp. 121–122](https://www.mat.uniroma2.it/~pasquale/dida/aa2223/asd2/aspvall1979linear.pdf#page=1) and [Biere, equivalent literal substitution, slide 125](https://cca.informatik.uni-freiburg.de/biere/talks/Biere-VTSA12-talk.pdf#page=125). The calculation here charges repeated quotients and their lifts on unary v1 words through the existing replay inequality. [E50a](../E/cycle50.md) uses directed clone cycles for prefix evaluation. [G32b](../G/cycle32.md) supplies a direct paired-XOR scanner. [G85b](../G/cycle85.md) marks proof evaluations. Here the G4 tensor is the entire answer relation of a single word, surviving local repetitions. Compare also repository §345 (`doc/plan/tensor_pv1/345_MATCHING_RANK.md`) on easy local minima with large additive rank and shared output descriptions §3 (`doc/plan/pv1_shared_output_compression.md`) on cheap full-rank tables. Neither is a replay estimate. No priority claim.

Review the modulus before thresholding, cost per tape level, reversal of implications, untouched classes and the restricted responder domain. Next test whether residual wide clauses can be confined to independently solvable components even when their global count exceeds the record budget. No unrestricted NoRef₂ or bare nonproof follows.

Run the fence with Python 3 and assertions enabled. Expected output is R86 256 11160 [2, 2, 3, 2, 3, 2, 2]. It checks terminal ordering on all two-name binary subsets with units and both r=1 geometries with one mask. It does not implement the replay interpreter or certify its asymptotics.

```python
from itertools import product
from collections import Counter

def closure(F,d):
    V=[i for i in range(-d,d+1) if i]
    R={(i,i) for i in V}
    for u,v in F:
        R.update(((-u,v),(-v,u)))
    for t in V:
        R |= {(i,j) for i in V for j in V if (i,t) in R and (t,j) in R}
    return R

def sat(F,b):
    return all(any(b[abs(i)-1]==(i>0) for i in c) for c in F)

V=(-2,-1,1,2)
B=[(i,i) for i in V]+list(product((-1,1),(-2,2)))
for t in range(256):
    F=[c for j,c in enumerate(B) if t>>j&1]
    R=closure(F,2)
    key={i:(sum((j,i) in R for j in V),min(j for j in V if (i,j) in R and (j,i) in R)) for i in V}
    b=[key[i]>key[-i] for i in (1,2)]
    okay=all(key[i]!=key[-i] for i in (1,2))
    assert okay==any(sat(F,w) for w in product((0,1),repeat=2))
    assert not okay or sat(F,b)

def check(labels):
    group=''.join(x*3 for x in labels)
    mask=[i%2 for i in range(24)]
    L=[-i if mask[i-1] else i for i in range(1,25)]
    F=[]
    for i,g in enumerate(group):
        C=[j for j,h in enumerate(group) if h==g]
        for k in range(1,6):
            F.append((-L[i],L[C[(C.index(i)+k)%len(C)]]))
    assert len(set(F))==120 and all(v==10 for v in Counter(abs(i) for c in F for i in c).values())
    assert 3*sum(6+abs(i)+abs(j) for i,j in F)==15*24*31
    assert [u>0 for u,v in F[::5]]==mask and sat(F,mask)
    R=closure(F,24)
    for i,j in product(range(24),repeat=2):
        assert ((L[i],L[j]) in R)==(group[i]==group[j])
    for bits in product((0,1),repeat=3):
        assert sat(F,[mask[i]^bits[int(g)] for i,g in enumerate(group)])
    S=[{j for j,p in enumerate(labels) if str(i) in p} for i in range(3)]
    return [sum(bool(s & U and s-U) for s in S) for U in [{j for j in range(4) if m>>j&1} for m in range(1,8)]]
a=check(('12','01','02','12'))
assert a==check(('01','02','02','12'))
print("R86",256,15*24*31,a)
```
