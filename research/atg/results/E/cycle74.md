# E74 · Full internal vectors and shorter native clocks

E for PI and independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex) §§1–3, 115–120 and 135–138. No separation assumption. The two results below use different grants. No native program gets a free circuit oracle.

## E74a · Audit of X68b and represented component interfaces

I pass [X68b](../X/cycle68.md). In a parent-before-child forest with common first root and no crossing edges, u≤v is an ancestor of v iff no edge starts below u and ends strictly above u but at most v (inequalities here refer to ordinal numbers). If the path skips u it gives such an edge. If it goes through u, such an edge either supplies a second parent on the path or crosses the path edge spanning its endpoint. An edge with p<u<j≤v cannot have j=u. Hence the strict endpoint test is correct. The binary decomposition with one separate leaf per input constraint is obtained by constant local refinement. The order can be inherited by replacing each bag with its ordered local nodes followed by its child subtrees. Baseline component input bits are obtained by evaluating the original ordered network. A mark at every affected external leaf and every intercomponent incoming leaf suffices. Each marked component instance has fewer forks than marks. Postorder within component order therefore gives an O(m)-gate computation after [E67a](cycle67.md) allocation, with all plugs from earlier components. The path functions used between forks exclude the fork combining the two changes. This independently checks the X68b counting and direction of propagation.

## E74b · All internal gate values on all supported probes

**Claim, proposed for review.** Use the true universal nonuniform AC⁰ expansion or its parity counterpart, m=a² and Eval for ηm gates on at most ηm inputs for any fixed positive standard fraction η as in E67. Take a represented ordered DAG of O(m) gates split into a topological list of components. Supply each component's E67c tree decomposition with its ancestry or X68b order. Use constant standard width and O(m) bags in total. Allow a port to carry **any** earlier gate's bit to a local input leaf. Give a represented baseline, polynomially many probes and a mask of potentially changed input leaves per component and probe. A port can be left unmarked if its source component has no marks at that probe. Every potentially changed external input occurrence must be marked. Supply an injection of all marks into O(m) slots, or a structural bound giving this promise by universal checks.

Then **all gates at every probe** have a joint evaluation rectangle. The same holds if the marked external bits are supplied by a represented O(m)-gate controller in total, using arbitrary earlier probes' internal values at specified gate addresses. Use one controller block before each probe, in probe order, with all taps and supports fixed in the supplied layout. There may be polynomially many probes, including empty blocks. A falsifier meets the hypotheses yet omits the rectangle, or invalidates the linear bound on the heavy evaluation stages.

The mask closure is a conservative certificate. For instance, if Θ(m) ports and gates are distributed over a disjoint family of pairs of components, each pair affected by only one of a many coordinate probes, only O(m) marks are needed. Charging every port for every probe can be superlinear.

### Two directions of information

Take a decomposition bag t with its local variables in fixed slots. Put each gate equation at one bag containing all its variables. Test each input equality at its own leaf. Do **not** constrain a designated output. Let I(t) be the set of bag assignments extendible to the subtree constraints, and O(t) those extendible to all constraints outside that subtree, excluding t's own tests. These are fixed-size truth tables. I(t) is computed by local compatibility with each child. O(root) is full. For a child x of t, take assignments of x compatible with some assignment of t satisfying O(t), t's local tests and compatibility with the other child's I table. This computes O(x). Missing children contribute no constraint. Gluing works because any variable shared across a cut occurs at both boundary bags. Therefore I(t)∩O(t) consists exactly of restrictions of global solutions. Each ordered deterministic component has a unique solution once the port bits are specified. Any one occurrence of a gate now recovers its actual value.

Compute baseline values and all baseline I tables by linear evaluations. For each tree edge, tabulate both unary transfers. Upward, fix the unchanged sibling's I and the parent's local tests, and map the child's I to the parent's I. Downward, fix the same constants and map the parent's O to the child's O. Local tests on internal nodes never change. Compute both sets of path functions with [E67b](cycle67.md) on fixed finite transformation monoids. Reverse the composition order for the second use. A height-dependent number of deep calls would be invalid.

### Linear retained data

Retain marked leaves and all forks with marks on both sides. Unmarked subtrees keep their baseline I. For each affected node, its I is obtained from the highest retained node in its subtree by a single precomputed upward transfer. Compute the retained I tables first, bottom up, applying child transfers up to just below the fork. For a top retained node get its O by baseline downward transfer from the root. At a retained fork compute each child's O from the fork's O and the **updated** sibling I. Continue by a baseline downward transfer to the next retained node. This computes every retained O top down.

An affected but nonretained vertex is on one of these paths and uses the corresponding partial transfer. For an unaffected vertex either the whole component is unchanged, or there is a first edge from an affected parent to an unaffected child on its root path. At that edge compute the new downward message from the parent's O and the affected sibling's updated I. Below it the baseline downward transfer is valid. Thus any specified gate bit needs only a constant number of retained table reads and fixed-size operations after selecting the relevant path endpoints. The endpoint selectors use masks and ancestry alone. They are independent of the probe values. In particular one can wire this constant reconstruction into a later port or controller tap without repeating an entire component.

### Cost and internal transfer

Order by probe, then controller before components, then component order, then bottom-up retained blocks before top-down retained blocks. Insert the constant reconstruction for each active port or charged controller pin. A marked external input feeding from an earlier observation also pays one reconstruction. Controller outputs reused by many marked leaves are ordinary wires. The total number of such blocks is linear, as each nonempty instance has at most twice its mark count in retained vertices. Use E67a on the mask of this polynomial range of ordered positions. One more O(m)-gate evaluation suffices. Finally recover the full polynomial rectangle by parallel shallow projections. Input ports left unmarked get the baseline because their earlier source was unchanged, inductively. Extra marks never hurt.

All index selections, validity guards and compaction are nonuniform shallow operations. Every constant multiple of m is available by [X61b](../X/cycle61.md) slicing. A universal check of the full rectangle tests local equations at every represented gate and probe, and controller edges at their nominated addresses. In the standard finite proof the construction always passes these checks. The guards and intermediate evaluation witnesses therefore imply the checks by true universal transfer. No induction over a predicate asserting existence of missing individual traces is needed.

This obstructs a countermodel for such supported probe lists even if intermediate wires are exposed. It does not cover arbitrary dense probes, data-dependent support addresses outside the supplied masks or devices without the decomposition. PI-91 does not provide Eval at a fixed fraction of a quadratic device, so this is a separate regime.

## E74c · Audit of Z72c and a logarithmic simulation cost

I pass the product-state sweep and absolute constants in [Z72c](../Z/cycle72.md). A left-to-right recopy with local delay handles flags moving one column left. The stale suffix past the new delimiter cannot be read. The unary overflow and answer-length tests can scan each index and rewind, costing only the total unary input size. Saturated tape reset between separate branch runs needs only the actually traversed interval. Small words bypass all simulation and use at most 2n+3 steps, with empty answer permitted. These checks preserve the inclusive update on which an output bit and halt can coincide.

**Strengthening proposed for review.** For every fixed standard integer k≥1, use ordinary v1 L_k and the two-sided D_k of Z72a (explicit yes or no halt on well-formed words). In the same PV₁ presentation,

    D_(k+1) ⇒ L_k,             L_(k+1) ⇒ D_k.

A falsifier is a model with a perfect source table but no target at the indicated larger clock. This improves the sweep exponents for k≥1 without a same-deadline assertion. The simulation method follows [Hennie and Stearns, §3, pp. 535–540](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/HennieStearns66.pdf#page=3). The explicit variant here gives the arithmetic accounting needed for this claim.

### Fixed-alphabet stack simulation

In the virtual fixed-tape program hold the three source scan symbols in finite control, hardwire each transition as in Z72c and retain the source state through all macro steps. The number of compiled states is O_k(q+1) and their serialized bit cost is O_k((q+1)log(q+2)). Neither multiplying by the source state nor copying its row into the finite transition rule costs extra execution time depending on q.

Represent each virtual tape by its scanned symbol and two stacks of symbols to the left and right, nearest first. Initially both stacks are infinite blank. A tagged first cell keeps walls and stalled moves exact. Copy the virtual input from the physical read-only tape including its sentinels. A head move pushes the written symbol to one side and pops the other. The number of stacks and stack alphabets are fixed independently of q for fixed k.

On physical work tape one, each stack has a track with level i reserving four successive segments of length 2^i. The first b_i segments are occupied, b_i in {0,1,2,3,4}, read from low to high levels. Start at b_i=2 everywhere. Unmaterialized levels are implicitly occupied by blanks in the first two segments. Read the digit at a level marker. A push adds one to b_0 and a pop subtracts one. At digit 5 replace by 3 and send +1 to the next level. At −1 replace by 1 and send −1. Thus every visited level after the first changes by one segment. The total occupied length through the last modified level changes by exactly one symbol.

To realize one operation, scan to the highest visited level h, writing each new digit and retaining the old one separately. If a new top level is needed, use tape two to duplicate the lengths of the preceding segments and initialize their blank tracks. The initial level is constant size. A constant number of prefix scans suffices. Tape two receives the selected stack's old occupied prefix through h in sequence, prepending the pushed symbol or dropping its first symbol on pop. Copy this stream back to the new occupied positions, maintaining all other stacks. Record the dropped symbol in the control. The old and new prefix lengths agree after that edit, so deeper levels retain their positions and sequence. Segment boundaries, temporary tags and tracks have a fixed alphabet implemented by constant-length binary blocks. All scans return home. Thus the update costs O_k(2^h) physical steps including all memory traffic. The output is emitted only as required by the target and is never used for scratch storage.

A digit initially at 2 cannot transfer until at least three incidents. After a transfer the digit is 1 or 3 and at least two more incidents are needed. After s stack operations at most floor(s/2^i) incidents have reached level i. Consequently h≤floor(log₂ s), storage is O_k(s+1), and summing the update costs over visited levels gives O_k((s+1)log(s+2)) physical time.

### Two reductions and coefficient absorption

Write T=(n+2)^k. For search to decision, capture the full source output and accept iff it verifies after a halt through T. The k-place unary clock and linear verifier in Z72c use O_k(T) virtual steps. Thus the new table costs O_k(T log(n+2)) physical steps. The target exponent k+1 absorbs the overhead for large n.

For decision to search, always select the greatest **currently occurring** name in the residual formula. Test its zero restriction by the source through the shorter deadline. Choose that branch on yes, the one restriction otherwise. On a positive residual at least one is positive, and each step removes the selected name. Keep chosen values indexed on the original assignment track, filling all unselected positions with zero. Reverse extension works because each discarded clause was satisfied by the chosen literal and all discarded literals in retained clauses were false. There are at most d distinct original names with 3d(d+1)/2≤n by unary pricing. Each restriction, input rescan, address traversal and branch reset plus decision costs O_k(T) virtual steps. Thus the physical cost is O_k((1+√n)T log(n+2)), which even fits exponent k+1 for large n.

Skipping names is important here. An extra factor n rather than √n in the simulation would give only exponent k+2 via this estimate. For either direction choose one fixed threshold absorbing all simulation constants, independent of q. A fixed trie below it and a prelude costing O(n+2) above it complete the deadline at every n, as in Z72c. No free loading, advice or preprocessing remains for either native target.

### Internal correctness

In a model with a perfect source, Z72a gives bounded induction first. All virtual and physical transcripts for these standard exponents have polynomial bounds in the combined input lengths. Use an explicit rectangular stack array through levels of length at most a constant times s+1, with heights specified by the bit length of the polynomial step bound. The invariant on processed operations counts carries at each level, compares the ordered occupied symbols with the virtual tape, and treats untouched high levels as blanks. To justify the size cap before use, induct on the prefix of operations. For each i the bound on visits through the current operation follows by successively counting transfers from lower levels. Two transfers require at least four incidents and in general j transfers require at least 2j. No first visit above the cap can occur. Digit changes conserve segments by 2·2^i=2^(i+1). On the copy sweeps the j-th emitted occupied symbol is exactly the j-th symbol of the edited prefix. Summation of visits needs only bounded arrays of counts and cumulative costs. These are bounded inductions on available polynomial records.

The greatest-name rule and the sum of first occurrence identifier lengths are verified by scanning the token and name arrays, with d distinct increasing indices whose j-th is at least j. The prefix-extension invariant quantifies over assignments of polynomial length. For the fixed threshold absorption one can majorize log₂(n+2) by O((n+2)^(1/4)) using the binary length and bounded induction on that length, clearing roots by fourth powers. This also works on nonstandard n. All integer exponent conclusions concern each fixed standard k, and do not use variable-exponent power totality.

## Reproduction and next tests

The finite Python 3 control checks 49,152 digit updates and 3,840 affected-to-unaffected path counts. Expected output is E74 49152 3840. It tests neither the asymptotic resource claims nor the arithmetic transfer. Run python3 -B verify.py --lean from atg for the common controls.

```python
from itertools import product
tests=0
for ops in product((-1,1),repeat=12):
    b=[2]*6
    hits=[0]*6
    for j,d in enumerate(ops,1):
        old=sum(x<<i for i,x in enumerate(b))
        for i in range(len(b)):
            hits[i]+=1
            assert hits[i] <= j//(1<<i)
            b[i]+=d
            if b[i] in (-1,5):
                b[i]-=2*d
            else:
                break
        assert old+d==sum(x<<i for i,x in enumerate(b))
        tests+=1
paths=0
for bits in product((0,1),repeat=8):
    marks=[0]*8+list(bits)
    for i in range(7,0,-1):
        marks[i]=marks[2*i]+marks[2*i+1]
    retained=sum(bool(marks[2*i] and marks[2*i+1]) for i in range(1,8))+sum(bits)
    assert retained==max(0,2*sum(bits)-1)
    for i in range(1,16):
        j=i
        enter=0
        while j>1:
            if marks[j//2] and not marks[j]: enter+=1
            j//=2
        assert enter==int(bool(sum(bits)) and not marks[i])
        paths+=1
print('E74',tests,paths)
```

For E74b test whether a weaker interface certificate can replace the conservative port masks while preserving the linear bound for all outputs. For E74c the same-exponent implications remain open here. The two logical directions above concern larger deadlines. Neither yields independence, a lower bound on arbitrary devices, or NoRef₂.
