# G567 — Exact shared-row weighted contraction and conditional copy rank

Finite combinatorial refinement of L548/G559 and PI214's contradictory-support component decomposition. It handles **counts and conditional compatibility tensors**, not merely existence. Use a sound-and-complete actual L548 conflict archive before interpreting compatibility as an actual finite ground-stage model. No uniform archive or all-stage SAT claim.

## 1. Shared consistent-row compression

Let each actual row choice variable v have a finite alphabet R_v and a positive integer (or rational) weight w_v(r) per row, with full assignment weight the product. The given finite forbidden supports are consistent partial row assignments. Connect two supports iff they require different rows of some common variable (the contradictory-support graph). Let C_1,...,C_s be its connected components, partitioning the supports. If a variable v occurs in two or more components, **all** its occurrences in those components require the same row a_v. Otherwise two distinct components have adjacent supports; moreover if one component used two different rows, either one would disagree with the row in another component and create an edge. This uses actual support literals only.

Call these variables shared, and all variables occurring in just one component private to that component. Variables never mentioned are free. For a shared variable use the bit t_v=1[r=a_v], with weights

    W_v(1)=w_v(a_v),  W_v(0)=Σ_(r≠a_v) w_v(r).

A singleton alphabet has only the on state, which can be fixed; all other states in off class behave identically for every constraint. This is exact quotienting for the **support constraints**, not a claim that those actual row values yield identical Horn closures or original arithmetic models.

For every component C_j and assignment t to its incident shared bits define f_j(t) to be the total weight of its private assignments avoiding every support in C_j given t. Use one for an empty satisfying private assignment and zero when no extension. Then the exact weighted number of full compatible row vectors is

    Z = (∏_(v free) Σ_r w_v(r)) · Σ_(t all shared) [∏_v W_v(t_v)] ∏_j f_j(t restricted to j).   (1)

Proof: for fixed t, each support's shared literals are true iff their bits are on, and private variables of distinct components are disjoint. All concrete off-row choices are unconstrained further by any support, so their weights sum to W_v(0), once per shared variable. Summing gives (1), including zero-factor cases. Each f_j is coordinatewise nonincreasing: turning additional shared bits on only activates more forbidden supports; the same private assignment cannot become valid by this change. No assumption of independence of the unconditional component events.

All factors can be computed by explicit enumeration of private variables for each shared-bit pattern. On a supplied acyclic bipartite incidence graph (component factors and shared-variable vertices), ordinary sum-product yields (1) without enumerating all shared bits: a variable sends its weight times the product of incoming messages at that bit; a factor sends the sum of its table times incoming messages over all other incident bits. Root anywhere, include its own table/weight and sum. Correctness by subtree induction, since children variables are disjoint after conditioning; cost O(sum over factors of their explicit table sizes times incident degree + incident edges), with arithmetic word lengths charged. Cycles require other exact contraction/expansion; no tree assumption about actual stage.

## 2. Positive association of compatible component events

Normalize weights to independent row probability distributions. Shared bits are also independent, with the corresponding normalized weights. Let F_j(t) be the conditional probability of avoiding component C_j, i.e. f_j divided by the product of all private alphabet weight sums for that component. These are nonnegative coordinatewise decreasing functions. Consequently

    Pr[all components avoid] = E_t ∏_j F_j(t)
                        ≥ ∏_j E_t F_j(t)
                        = ∏_j Pr[component j avoids].                          (2)

Elementary proof without any external probabilistic theorem: for two decreasing functions F,G on independent bits, induct on bit count. Conditional on the last bit, use induction for the other bits. The conditional mean of each decreases when the last bit changes from 0 to 1, and the one-bit covariance is p(1−p)(Fbar(0)−Fbar(1))(Gbar(0)−Gbar(1))≥0. Therefore E FG≥E F E G. The product of any finite number of nonnegative decreasing functions is decreasing, so iterate this pair inequality. Fixed singleton bits make no change.

This quantitative bound can be strict: two components forbid (t=1,x=1), (t=1,y=1) respectively, with independent fair bits. Each has avoidance probability 3/4, while joint is 1/2+(1/2)(1/2)^2=5/8>9/16. The supports share the same required value and are not contradictory. This is not a lower bound on uniform distinct projected finite models: distinct compatible row vectors may yield identical diagrams. If actual complete L548 archive holds, any positive Pr certifies existence of a compatible finite diagram, and (2) bounds the probability of a compatible choice under those explicit weights. It refines the componentwise existence argument while not assuming any component's marginal positivity.

## 3. Exact copy tensor rank on a component cut

Split the **components** into two sets. Only variables incident to a component on both sides couple the sides; call this shared separator S, with r non-singleton bits (fixed singleton rows are omitted from rank indices). On each side enumerate or specify its valid local configurations, including assignment a to these r compressed bits; side configurations also contain local private and side-internal shared assignments. Let A_L,A_R⊆{0,1}^r be the bit patterns admitting such a local compatible extension. They are downward-closed (turning separator bits off cannot violate any support). Every full compatible vector is exactly a pair of side configurations agreeing on the separator bits, together with a **single** original row value per off bit chosen from its equivalence class. In this compressed description the latter multiplicity/weight is supplied once per shared bit as in (1).

The unweighted compressed gluing matrix M between the two local-configuration lists has entries 1[a=b]. Reorder by separator labels; it is a block diagonal collection of all-ones rectangles for common labels, plus zero rows/columns. Therefore over every field

    rank M=|A_L∩A_R| ≤ 2^r.

If each separator pattern has a compatible extension on each side, this rank is exactly 2^r. This is the exact size of the shared **compressed copy** interface, not the rank of an arbitrary original row equality interface. If every concrete shared row label were copied separately, the corresponding rank is instead the number of common feasible concrete labels: sum over common bit patterns of the product of the concrete off-alphabet cardinalities (one on choice). If the compressed copy matrix is weighted by a nonzero scalar per common label, the same rank holds over fields where these scalars remain nonzero; positive rational counts ensure this over Q but not necessarily over finite characteristic. Summing all shared labels out can lower rank; no claim of rank preservation for a projection that discards the copied interface.

The compressed gluing description and bit width are independent of how large the shared row alphabets are. It is a genuine constraint quotient, not a bound on how much information the original actual term closure retains about these rows. Actual supports and a complete archive must still be certified before any positive assignment can be lifted to an actual finite-stage Horn closure. No claim of a uniformly small number of shared rows or actual component decomposition width.

## 4. Finite controls

`experiments/choice567.py` compares exact integer weights by (1) against direct full-row enumeration, verifies monotonic factors, positive association by integer cross-multiplication, and conditional cut rank/counts over F2 and F3 on finite support archives. Tests use explicit finite combinatorics, not the full actual arithmetic-stage archive.

Control result: `weighted exact contractions=400; factor monotonicity checks=4498; nontrivial shared cases=260; nontrivial cut cases=151; strict association cases=255; rank checks=800`.
