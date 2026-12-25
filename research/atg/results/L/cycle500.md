# L500 — genuine hypercube minor in the explicit sparse bitonic congruence network

Cycle 500. Dependencies L492 sparse genuine ground congruence, E493 polynomial EF proof transport, L484/PI204 all-pairs clique limitation, PI205 canonical color encoding. This is a concrete structural width bound on the actual **unsimplified chosen comparator representation**, not on all equivalent encodings, not a proof-size lower bound, and not a proof of actual-stage SAT or original bare PV₁ nonproof. Its object is the genuine function/relation record lists of the actual finite ground stage.

## 1. Fix the explicit representation

For one actual same-symbol list from L492 with m≥2 records, pad to N=2^h≥m, N<2m unless already a power of two. Use the literal recursive bitonic sorting network with a fresh wire variable for every intermediate record field, retaining dummy rows with the actual active flags. Each comparator has two input records, two output records and compares the actual lexicographic key (active flag, complete argument-color tuple), carrying the whole payload. Intermediate output fields are fresh even where a particular input assignment happens to make a comparison trivial. These are syntax graph vertices, not particular satisfying values. No constant propagation, proved gate equality merging or special removal of dummy traffic is performed here.

The **high-level comparator factor graph** has a factor scope containing all color/Boolean input and output fields of a comparator, with edges between every pair in that scope (its primal graph). For a chosen function symbol use the result color field as a payload; for a relation use its truth bit. Write p_(i,l) for this payload on wire position i at layer l of the *final bitonic merge*, after the two half sorters and before/through that merge. The branch-set proof below uses only those fields, so it is independent of key arity and any actual arithmetic equalities imposed elsewhere. At N≥4 the preceding two half sorts end in dedicated fresh record outputs even if their inputs contained repeated colors or copied dummy constants. At N=2 use the distinct genuine application result / atom names (or dedicated initial copy wires); the structural bound is trivial at this size.

The last full bitonic merger has h layers of disjoint comparisons. Enumerate wire positions by h-bit binary strings. At successive layers it compares every pair i, i xor 2^b for b=h−1,h−2,...,0. Indeed compare opposite halves first, then both recursively in halves, then quarters, etc. Every position participates once in each layer.

## 2. Exact hypercube minor in the high-level graph

For each wire position i, take the branch set

    S_i = { p_(i,0), p_(i,1), ..., p_(i,h) }.

These branch sets are disjoint by the fresh-wire representation. Each is connected because that wire's consecutive input and output payload occur in one comparator factor scope at every layer. At the layer comparing i with j=i xor 2^b, their input payload variables occur in that same comparator scope, giving an edge between S_i and S_j. Contract each connected branch set; delete other vertices and unnecessary edges. The remaining graph contains exactly the required edges of the h-dimensional hypercube Q_h on N vertices. Therefore Q_h is a minor of the actual unsimplified high-level per-symbol sorting graph. This needs no assumption about which comparisons swap, the true values of PV functions, or whether the particular ground stage is satisfiable.

If the comparator factor is decomposed into smaller scopes, the preceding clique argument cannot be used blindly. The following same minor works for one explicit standard bit-level realization, sufficient to rule out assuming that mere fan-in-two conversion cures the structural width.

## 3. Same minor in an explicit fan-in-two mux CNF

Choose any one payload bit (for a function use a designated bit of the encoded result color; for a relation its truth bit). Each comparator calculates a swap bit s from the actual key circuit, then for the selected two payload bits a,b writes fresh output bits

    a' = g_a OR h_a,   g_a=(NOT s) AND a,   h_a=s AND b;
    b' = g_b OR h_b,   g_b=(NOT s) AND b,   h_b=s AND a.

These are separate dedicated AND and OR gate variables for each output, with full ordinary Tseitin equivalences. Comparator orientation affects the definition of s, not the mux graph. Treat every gate's Tseitin CNF as literal clauses and the graph as primal clause-variable graph. There are edges a−g_a, b−h_a, g_a−a', h_a−a', and symmetrically; each edge occurs in a defining gate clause. If NOT s is separately defined or literal, this changes nothing.

Augment each wire i's branch set with its own output-side two AND gate variables g_i,h_i at each compared layer, and corresponding input/output payload variables. Inside branch i, the same-side input connects through g_i to the new output, and h_i attaches to that output. These branch sets remain disjoint: swap/control/key bits are deliberately excluded and the dedicated payload gates of different outputs are distinct. The opposite input b has an edge to h_a in the other branch, and vice versa. Thus the designated payload layer branch sets again realize Q_h as a minor. Padding cells may have known original input colors, but final merge input bits are dedicated earlier sort outputs for N≥4, and no dummy constant propagation is used.

This is a theorem for the specific unsimplified explicit mux realization just described, which is a valid literal implementation of L492/E493. It is not asserted for every possible comparator synthesis, shared-subexpression netlist, proof simplification or alternative congruence encoding. In particular a circuit that soundly eliminates a known dummy or redundant comparison changes the graph. The same conclusion need not follow merely from the abstract operation "sort."

## 4. Elementary lower bound on hypercube treewidth

We prove a concrete near-linear lower bound without invoking a quoted graph-width theorem for the cube. Let a,b be vertices of Q_h. The canonical path changes their differing coordinates in increasing index order. At stage k=0,...,h the path position is

    z^(k) = (b_1,...,b_k, a_(k+1),...,a_h),

allowing equal successive positions when a coordinate does not change. For a fixed vertex z and stage k, exactly 2^k·2^(h−k)=N ordered endpoint pairs (a,b) have z^(k)=z: the unseen prefix of a and unseen suffix of b are free. Thus at most (h+1)N ordered pairs have a canonical path through any specified z (possibly counted more than once).

If deleting a separator R disconnects two vertex unions A,B with |A|,|B|≥N/4, every canonical path from A to B meets R. Counting ordered pairs and then overcounting their visits to R gives

    (N/4)^2 ≤ |A||B| ≤ |R|(h+1)N,
    hence |R| ≥ N/[16(h+1)].

Now take any finite tree decomposition of Q_h of bag width w (bag size at most w+1). Assign each cube vertex to one bag containing it. A weighted centroid of the decomposition tree exists (walk toward any component of weight>N/2 until no such component remains), with each remaining tree component carrying at most N/2 assigned vertices. Removing that centroid bag R disconnects graph vertex components of size≤N/2: each vertex not in R has its connected bag-occurrence subtree entirely in some one tree component, and an edge between two such vertices forces a common bag, so a graph component cannot span different tree components. If |R|≥N/4 the desired bound holds immediately. Otherwise the remaining >3N/4 vertices have components of size≤N/2. If one has size between N/4 and N/2, choose it as A; take all others as B. If all components have size<N/4, greedily collect components until A first has size≥N/4, then |A|<N/2 and B has size>N/4. In either case the prior ordered-path count applies.

Consequently

    tw(Q_h)+1 ≥ N/[16(h+1)].

Treewidth is monotone under minors: for edge contraction of u,v replace both names in every bag by the merged vertex (their occurrence subtrees touch in a common edge bag, hence unify connectedly); deletion drops a vertex or edge and does not increase width. Applying this elementary fact to §§2–3 yields

    tw(unsimplified selected bitonic representation)+1
       ≥ N/[16(log₂ N+1)].

Equivalently it is Ω(m/log(m+2)) for an actual growing same-symbol record list. The lower bound is weak at tiny m but structural and unbounded. The actual effective ground syntax enumeration of L468/PI203 eventually includes arbitrarily many distinct applications of a fixed genuine ordinary PV positive-arity symbol (e.g. repeated successor on successive distinct term syntax). Thus even after eliminating the literal all-pairs clique, the **unsimplified chosen bitonic network encoding** does not admit a uniform fixed primal width across all actual stages. This is in the size m of one actual group; arbitrary enumeration schedules provide no claimed bound on its rate relative to the whole stage index. It does not establish Ω(m) width, nor a lower bound on optimized sparse networks or the shortest EF refutation.

## 5. Separate constructive upper bound and consequence for strategy

There is a simple genuine path decomposition of each *isolated* per-symbol sorting network. For each successive comparator layer take a bag containing its entire input record layer, output record layer and all local comparison/mux/copy gate fields. Each intermediate wire occurs in consecutive bags, and every comparator definition is fully contained in the respective bag. Terminal adjacent checks attach a final bag with the final output record fields and local check gates (or a charged extra layer). For high-level records of arity r, this has maximum bag size O(N(r+1)) (flag/payload/optional comparison bits included). For the explicit bit-level network with label width ell, each layer has O(N(r+1)ell) color/key/mux fields and local gate variables; a layer bag of that size contains all their clauses. Input and output record aliases or named formula variables can be included where actually referenced. For the isolated network, repeated input references can be made explicit input copying; including those corresponding actual input variables as necessary in the initial bags preserves connectivity. This upper bound is linear in record count for fixed arity (and bit-width factor), independent of the O(log² N) number of comparator layers. It does not automatically bound the **combined** ground graph: the same term color may feed different symbol lists and genuine imposed formulas, inducing additional connections and longer necessary interface occurrence ranges. One must supply a decomposition of that complete graph for L492/PI206 methods.

The practical implication is precise: replacing all-pairs scopes by sparse bitonic gates avoids the original quadratic clique construction and preserves EF proof transport, but this particular representation still carries near-linear separator width from routing payloads, even with arity one and ignoring key gates. Thus a proposed all-stage fixed-width nonzero invariant needs a genuinely different verified representation, e.g. shared application table or specialized algebraic contraction, or an actual sound simplification exploiting concrete equations. Using an ordered partition DP or gap-polynomial count on a supplied sparse decomposition remains mathematically correct; its width hypothesis is not provided by this network merely being near-linear size. Congruence key sorting and canonical color counting still do not decide original L₂. No actual all-stage satisfiability, arbitrary proof lower bound, or optimized factor-graph width claim follows.

[Finite control](../../experiments/minor500.py) constructs literal comparator payload graphs for several powers of two, explicitly checks disjoint connected wire branch sets and all cube cross edges (including separate mux-gate nodes), verifies exact canonical-path visit counts on small cubes, and checks layer bag edge/connectivity coverage. This is finite structural validation of the stated representation, not a general treewidth solver or full PV-stage proof.
