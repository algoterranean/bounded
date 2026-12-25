# E67 · Batch evaluation with represented tree decompositions

Cycle 67, execution geometry. Proposed proofs for PI and hostile review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex) §§115–127, [X61b](../X/cycle61.md), [X63c](../X/cycle63.md). No separation premise. Original ordered gates, constants and v1 words. This concerns the execution grant in H67-GAP. It supplies no alternate native instruction or SAT verifier.

**Claim.** In the true universal nonuniform AC⁰ expansion or its parity counterpart fix a nonstandard a, m=a² and Eval through ηm gates on at most ηm inputs for any positive standard fraction η. Fix standard constants for all O bounds and a width bound. For every represented ordered binary circuit of O(m) gates with a represented bounded-width tree decomposition as specified below, every represented baseline, and every polynomial-size represented family of flip sets in which each coordinate occurs only a bounded number of times, the joint output bitmap exists. The probes, topology, input addresses and gate labels can *all* vary. A second result below replaces bounded treewidth by sparse sharing with an ancestry certificate. A falsifier is a model and legal data satisfying the indicated bounds in which the corresponding bitmap is absent. A represented decomposition is a genuine additional hypothesis for dynamically wired devices.

## E67a · Dynamic allocation in pure nonuniform AC⁰

For any U≥2 and budget 1≤B≤U there are polynomial-size constant-depth Boolean circuits mapping an arbitrary U-bit mask of weight ≤B to an **order-preserving** injection of the active positions into 2B positions. Holes can remain. The result extends to B>U by identity. The opposite would require absence of such a family for some budget sequence. This is a standard finite circuit assertion proved here. The application will use only universal consequences concerning masks generated from the legal input.

Round U up to a power of two with zero padding. Write h=log₂ U and δ=1/(16h). For every interval of the complete dyadic tree estimate its count k by an integer between (1−δ)k and (1+δ)k, simultaneously for every mask. Here are details ensuring that this step has constant depth.

For every integer threshold t in 1 through U use an OR of the selected inputs, selecting each position independently with probability 1−2^(−1/t). This random gate has success probability 1−2^(−k/t). For k≥t it is at least 1/2. For k≤(1−δ/2)t it is at most 1/2−c/h for an absolute c>0. Take an AND of b=ceil(C h) independent trials, then an OR of 8·2^b independent copies of this AND. The upper case succeeds with probability ≥1−exp(−8). The lower case succeeds with probability ≤8(1−2c/h)^b≤1/16 for a suitable fixed C. Repeat that AND-then-OR construction with b'=ceil(10h) and 2^b' copies. In the upper case failure is ≤exp(−(2(1−exp(−8)))^b'), in the lower case success is ≤(1/8)^b'. Finally AND U² independent copies. Errors in either promised regime are exp(−Ω(U²)) or smaller. A union bound over all 2^U masks and polynomially many interval-threshold pairs fixes all wires in advance. Handle bounded exceptional U by truth tables. Taking the largest passing t, default zero, gives k≤estimate≤k/(1−δ/2)≤(1+δ)k. No consistency is assumed in the gap.

Split [0,1) recursively between children in proportion to **their** estimates, arbitrarily on an empty node. Along the path of any selected position its final interval length is at least

    ((1−δ)/(1+δ))^h / k_root ≥ 1/(2B).

Indeed the true child-to-parent fractions telescope and each distortion costs at most (1+δ)/(1−δ). Map the selected leaf with left endpoint L to floor(2B L). These positions increase strictly. Each L is the sum, over right turns, of the product of preceding ratios times the corresponding left fraction. All inputs for that leaf occupy O(h²) bits and the common denominator is a product of h integers of O(h) bits each. Compute exact products and the final quotient using [Hesse, Allender and Barrington, Theorem 5.1](https://people.cs.rutgers.edu/~allender/papers/division.pdf#page=12), which puts iterated multiplication and division on polylogarithmic inputs in FO. To sum polynomially many in h nonnegative numerators, take the coefficient at offset d of the product of factors 1+2^d v_j with 2^d greater than their sum. The d bits at that offset are the sum. All bit budgets remain polylogarithmic. Parallel construction at all leaves is polynomial with constant depth. There is no exact dense prefix rank or sorting assumption.

## E67b · Forest products with a fixed finite monoid

On any represented rooted forest of O(m) nodes with supplied ancestor relation and parent-before-child order, label the edges by arbitrary elements of a fixed finite monoid M. All ancestor-to-descendant path products in downward order can be returned jointly by shallow operations and a fixed number of O(m)-gate evaluations. Empty paths have identity product. The negation requires a legal instance lacking the joint array or failure of this resource bound. Although the shallow array can be quadratic in m, no such budget is requested of Eval.

Induct lexicographically on the size of M and the size of the allowed alphabet. If all letters are units, a gate block per node computes every root prefix by a constant-size table lookup with its parent prefix. Cancel the upper endpoint prefix on the left by group inversion to obtain any path product shallowly. An empty alphabet needs no work.

Otherwise choose a nonunit c from this fixed alphabet. Delete the c edges and solve every c-free path at once by the smaller alphabet. The remaining ancestor relation follows by the old relation and absence of a c edge on the interval. Next use the local divisor

    M_c = cM ∩ Mc,     (xc) ∘ (cy) = xcy.

It is well-defined by writing this result either as (xc)y or as x(cy), closed, associative by ordinary multiplication, with identity c. It omits 1 since a one-sided inverse in a finite monoid gives a unit. Compare [Diekert and Walter, p. 129:4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.129/LIPIcs.ICALP.2016.129.pdf#page=4).

Make a second forest on the c edges, each joined to its nearest strict c ancestor if present. Parenthood is an interval test and ancestry is inherited. Give the link between consecutive occurrences the label c u c, with u the intervening c-free product. Solve the smaller-monoid problem there. On any original path with c edges choose the first and last ones shallowly. The product in the second forest from first to last is exactly the original product from that first c through the last c, including both. For just one occurrence this uses the empty product c. Multiply by the c-free prefix and suffix. This proves the induction. Removed nodes can be padded as isolated vertices, keeping the original order. The recursion tree is constant for fixed M. Each deep evaluation has only linearly many constant-size blocks, with dynamically chosen pointers determined in shallow depth.

## E67c · Dynamic probes on bounded-treewidth devices

Use O(m) bags in a rooted binary tree, bounded bag size, a supplied parent-before-child listing and its ancestry relation. All these certificates can be checked by bounded-number tests. Require a bag containing each gate and its input gates, and connected occurrences of each gate. For an ordinary width-t decomposition of the underlying undirected graph, adjoining to each bag the at most two predecessors of each member gives bag size ≤3(t+1). Connectivity is preserved because each new occurrence subtree attaches along an original edge bag. Thus for fixed advised bounded treewidth layouts these extra data can always be advised. A standard decomposition can be reduced to linear size by contracting adjacent containment edges, rooting and charging each remaining nonroot bag one new vertex, then duplicating branch bags to make it binary. Dynamic inputs in the theorem supply the certificate already in the required shape.

Assign each local gate constraint to one suitable bag and require the circuit output to be one at a bag containing it. Use one extra leaf per constraint if needed, replacing a bag with a bounded number of binary copies. This has shallow indexing because each gate belongs to its own constraint and each bag has constant capacity. On the baseline, the table at a bag lists assignments on its vertices extendible to all constraints in its subtree. Compute it by testing local constraints and compatibility of each child on the intersection. The running-intersection property permits gluing the extensions, so a nonempty root table means exactly output one. Each table is one among a fixed number of states using padded local positions. One bottom-up O(m)-gate circuit gives every baseline table.

Put every input check on its own leaf. For a child-to-parent dependency, tabulate the unary function sending a possible new state at that child to the parent state when all other dependencies have baseline values. There are finitely many such functions. Label the downward edge by this function and multiply by composition with the higher function on the left. E67b therefore gives every upward unary transfer simultaneously.

For each probe mark the input leaves at changed coordinates. Keep marked leaves and the nodes with marks in both child subtrees. A probe with t>0 marks has exactly t−1 such forks. Empty probes have baseline output. Ancestor tests suffice to select all retained nodes, the nearest retained descendants on each affected branch and the highest retained node. Between a retained node and the child of its next fork, use the precomputed transfer. At each fork recompute its table with both incoming changes. Finally propagate the highest retained table to the root. The number of retained node-probe pairs is O(m) by the stated coordinate congestion and the number of input occurrences. More generally it suffices that the sum of changed leaf incidences be O(m).

Enumerate all polynomially many possible pairs by reverse tree order first, then by probe. Apply E67a to this dynamic mask. With a standard linear upper bound B on retained pairs we obtain a topologically ordered allocation in 2B slots. Each slot is a constant-size gate block with the actual shallowly selected tables and pointers, or a dummy. Precompute the necessary transfers rather than scanning a path in the slot. Use one more O(m)-gate evaluation and project the outputs shallowly. If the more general total-incidence bound needs a certificate, supply an injection into B positions checked by pairwise inequalities. The standard congestion version needs none.

## E67d · Sparse sharing even at unbounded treewidth

There is also a direct extension to a DAG on O(m) vertices with its represented transitive closure. This relation has a bounded-number check by the defining recurrence along the given gate order. For each probe p let R_p consist of vertices reachable, inclusively, from changed input gates. Let t_p count those changed inputs. It suffices to have

    Σ_p [ t_p + Σ_{v in R_p} max(0,outdegree(v)−1) ] = O(m).

Count repeated pins separately. This condition can be witnessed by an injection of the charged items into a linear budget, retaining one distinguished outgoing pin per nonterminal. In particular all a coordinate flips work for arbitrary layouts with total excess fanout O(a) and the stated reachability certificate.

In the graph on R_p every non-source has one or two affected pins. Let f count vertices with two. The edge count by indegree is |R_p|−t_p+f and by outdegree it is at most |R_p| plus the displayed excess, proving the bound on f. Keep sources and these two-pin gates. Between kept gates every affected vertex has one affected predecessor. Its difference from baseline propagates by the unary sensitivity AND of X63c. For a requested affected pin take the last kept ancestor of that pin's vertex, including the vertex itself, by maximal gate ordinal. It is unique because following the unique affected predecessor backwards reaches that kept vertex before any other kept ancestor. Every intermediate vertex on the connecting interval lies on the same chain. Thus the transfer is a shallow AND using the certified relation. The chain may branch off towards other pins without invalidating its answer on this path. At a kept two-pin gate compute the exact difference by its truth table. The same rule recovers the final output if affected. Compact the retained gate-probe mask in original gate order by E67a and evaluate the resulting O(m) gates.

## Transfer, costs and controls

Each algorithm uses a fixed number of evaluations through a fixed standard multiple of m, available by the constant slicing of X61b. All other operations, including layout, one-hot selection and projections, use polynomial-size nonuniform AC⁰ names. The claims are internal in the specified expansion because the universally quantified checks of all intermediate vectors and certificates imply agreement with any actual evaluation at a nominated probe, a standardly true guarded shallow implication. The ordinary evaluation at each nominated probe is available by slicing. The proof uses no bounded induction on statements quantifying over uncollected vectors and no arbitrary assumption of external accuracy for an internal SAT solver.

Consequently the X63c finite-fragment test with Θ(a) satisfiable tautology probes excludes sparse approximants accepting only o(a) words in either class when the certificates are available. Add the fixed evaluation requests above, choose the first rejected probe if any and require its evaluation and explicit satisfying witness. The approximant cannot meet that fragment. This supplies no joint bitmap on arbitrary quadratic lists or unrestricted circuits. Fixed fanout two alone need not bound the charge in E67d. For example, merging a inputs then iterating Θ(m) binary diamonds reaches every diamond from every changed input. E67c handles that particular example.

To reproduce the local control run the following in Python 3.10+ or use the integrated suite for earlier checks. Expected and observed counts are 256 and 15309. The first varies eight-bit masks under small dyadic distortions. The second tests local multiplication on the transformation monoid on three points.

```python
from itertools import product
from fractions import Fraction as F

def verify(a):
    n = sum(a)
    slots = []
    def rec(w, l, r):
        if len(w)==1:
            if w[0]:
                assert r-l>=F(1,2*n)
                slots.append(int(2*n*l))
            return
        if not sum(w): return
        t=len(w)//2
        x,y=101*sum(w[:t]),99*sum(w[t:])
        p=l+(r-l)*F(x,x+y)
        rec(w[:t],l,p)
        rec(w[t:],p,r)
    rec(a,F(0),F(1))
    assert slots==sorted(set(slots))
    assert not slots or max(slots)<2*n

for a in product(range(2),repeat=8): verify(a)
M=list(product(range(3),repeat=3))
def mul(x,y): return tuple(x[y[i]] for i in range(3))
tests=0
for c in M:
    if len(set(c))==3: continue
    tab={}
    for x,y in product(M,repeat=2):
        i,j=mul(x,c),mul(c,y)
        z=mul(i,y)
        assert tab.setdefault((i,j),z)==z
        tests+=1
print(2**8, tests)
```

**Review and next test.** Check dynamic masks, ordering, path orientation, monotone width budgets and ancestral certificates separately. No theorem here computes reachability of an arbitrary ordered DAG in linear gates, proves native H40-SQUARE or settles the exact square. A stronger test is to obtain joint evaluation at fixed fraction with no ancestry certificate even for an arbitrary topological listing of a tree.
