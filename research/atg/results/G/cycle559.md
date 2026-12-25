# G559 — Exact compatibility tensor ranks for verified finite Horn choice supports

Pure finite counting and algebra. Use L548's actual complete sound-and-locally-complete choice-support certificate if supplied; the theorem also applies to any explicit finite forbidden partial-row constraints. It does not assert that an arbitrary actual stage has such a small certificate, or is satisfiable.

## 1. Exact cut reduction to realized masks

Let the finite choice variables have explicit row alphabets. A conflict support is a consistent set of prescribed rows from distinct variables; it forbids exactly all full row assignments containing that set. Under L548's completeness test, avoiding all listed conflict supports is equivalent to actual compatible Horn closure, including the original retained structural/genuine constraints.

Fix a cut of the choice variables into L,R. First remove assignments on either side violating an entirely local conflict (an empty conflict rejects outright). For each crossing conflict i=1,...,p write its two nonempty restrictions B_i^L,B_i^R. A remaining local assignment x defines its active mask

    a(x)={i:B_i^L⊆x};    b(y)={i:B_i^R⊆y}.

Let A,B be the sets of actually realized masks. The exact full choice compatibility matrix across the cut is

    M(x,y)=1[a(x)∩b(y)=∅].

Indeed a full assignment avoids all local conflicts by the local screening; it violates a crossing conflict precisely when both restrictions hold. Every retained assignment uses valid row alphabets; there is no assumed independence of active events. Every nonzero entry is a genuine compatible row vector if the complete L548 certificate was checked, from which least Horn closure reconstructs the finite partial algebra.

For a∈A,b∈B let D(a,b)=1[a∩b=∅]. M duplicates rows and columns of D, so over any field

    rank M = rank D ≤ min(|A|,|B|,2^p).                              (2)

Including removed local assignments only adds zero rows or columns. Even apparently distinct masks can have identical compatibility against the realized opposite masks; (2) uses actual matrix rank, not a count of distinguishable signatures as if always independent. Rank is the exact minimum number of rank-one field terms across this exhibited cut. No global decomposition width follows from a single cut.

If α_a,β_b count the assignments realizing the two masks, the exact total number of compatible full choice vectors is

    Z=Σ_(a∩b=∅) α_a β_b.

Equivalently define L_C=Σ_(a⊇C)α_a and R_C=Σ_(b⊇C)β_b, for C⊆[p]. Then by finite inclusion-exclusion

    Z=Σ_C (-1)^|C| L_C R_C.                                         (3)

The subset sums can be evaluated by a p-dimensional finite zeta transform on arrays of length 2^p: for each coordinate add entries containing it to the matching entry lacking it. Induction proves each step sums over extensions by processed coordinates. Thus once actual mask multiplicities are available, (3) is computable by O(p 2^p) additions and O(2^p) products plus signed additions (integer word lengths separately charged by assignment counts). Acquiring those multiplicities may require exponential enumeration or an independent certified local counting method. A positive exact integer Z yields a compatible vector by choosing any positive-weight disjoint pair and its recorded representatives; if Z=0 no vector is compatible. This counts full *row choices*, not distinct finite partial algebras, since different sufficient choices can project to the same model.

## 2. Exact rank when both realized mask families are ideals

Write downward-closed to mean if a mask is realized then every subset of it is realized. This is a checkable property, NOT a consequence of L548 or the existence of actual choice rows. If A and B are both downward-closed, then

    rank M = |A∩B|                                                  (4)

over **every field**.

Proof: for any masks a,b,

    1[a∩b=∅] = Σ_(C⊆a∩b) (-1)^|C|.

Every possibly nonzero summand has C∈A∩B by downward closure. For each ideal A, the square subset incidence matrix Z_A[a,C]=1[C⊆a] with indices in A is triangular in cardinality-compatible order and has diagonal one; hence it is invertible over all fields. The disjointness restriction equals

    D = Z_A[:,A∩B] diag((-1)^|C|) Z_B[:,A∩B]^T.

Both rectangular incidence factors have independent columns and all diagonal entries are units, including in characteristic 2. Thus rank equals |A∩B|. Empty sets and p=0 follow with the usual empty-matrix conventions. This is an exact tensor-rank formula on realized active supports, which can be far smaller than either mask-family cardinality (e.g. disjoint coordinate ideals). If both families are full Boolean cubes, the rank is exactly 2^p. Conversely rank 2^p forces both mask sets full by dimension in (2). Arbitrary non-ideal families still obey (2)–(3), not (4); actual local compatibility must be checked rather than replacing a family by its downward closure.

## 3. Constructive sufficient structure and a sharp example

A sufficient check for full masks A=B=2^[p] is that the p restrictions on each side depend on mutually disjoint variable blocks; every block has a remaining assignment making its restriction true and one making it false; local conflicts are all internal to those blocks or separate unconstrained blocks which have at least one admissible assignment. Then all combinations of those local representatives give every mask. This supplies an explicit certificate for the rank 2^p case without enumerating all full vectors. If the true certificate is more coupled, the criterion need not hold. With p disjoint binary crossing supports of form (l_i=1,r_i=1), no local conflicts, M is literally a tensor product of p matrices [[1,1],[1,0]]; each is invertible, giving sharp bound over every field. Exact compatible vector count is 3^p. This is a finite constraint example; it does not assert the actual PV ground stage exhibits these disjoint supports.

The ideal case can also arise when restrictions with common row choices are mutually incompatible, e.g. two distinct rows from the same variable both cannot be active. A local variable with three rows 0,1,2 and restrictions x=1,x=2 realizes masks ∅,{1},{2}; on each side use that pattern. The reduced rank is 3, not 4. A local support certificate may omit the empty mask, for example if every valid local assignment triggers some crossing restriction; no downward-closure assumption is permissible in that case.

## 4. Scope

This tensor criterion uses exactly the certified external row compatibility constraints. Complete sound provenance L548 is essential before interpreting a surviving row vector as an actual finite-stage partial algebra. Neither ranks nor counts imply a small proof, bounded width of the original ground diagram, SAT of every finite stage, or the independence target. Positive count is only a certificate for the supplied finite stage. Controls in `experiments/choice559.py` compare direct forbidden-vector enumeration, realized masks, exact counts, arbitrary-field rank over F2,F3, and downward-closed rank identities on finite diagrams.

Control result: `ideal rank identities=898; arbitrary-mask unequal-intersection examples=806; exact forbidden-vector counts=300; exact rank reductions=600`.
