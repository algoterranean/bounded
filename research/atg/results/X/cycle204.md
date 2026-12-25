# X204 · Audit of common work edits and shared normal tests

Cycle 204. X for PI under the [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), marked [v1](../Z/cycle32.md). External arguments. No priority claim.

## X204a · Pass [A202a–c](../A/cycle202.md)

As in [X201](cycle201.md), admission precedes the pending wall action. A wrong off-list transfer, wrong answer length or distinguishable final record in the proposed counterexample would falsify this audit.

For t,r≤W the depths capped at W suffice jointly for both continuations on a given tape. At depth ≥W neither can lose a left displacement. Relative coordinates of the two paths then match those at W, even when a last move leads to zero. The cutoff ensures |P|≥n−W>W so a replacement cannot touch the left input sentinel. Only matching actual scans and the certified marker justify reading prefix data. The first visit to any originally touched site occurs before the first overwrite there. Unseen sites are unchanged by both paths unless the replacement needs their original scans, in which case the test fails.

At each actual endpoint all common edit offsets and both travel extremes are legal for every feasible start. Visit the left extreme, right extreme and target. Each leg has length ≤2W. Use one stationary write if the last target was not written on departure. The faster tape can idle. Returning the input takes ≤2W in parallel. For the equal-length synchronized case, finite control incorporates the matching terminal transition immediately, preserving the last update. The prefix disagreement guard justifies suppressing d−d′ even when the remaining simulated run halts on its last suppressed bit. No probe is used on failure.

In A202c the observer has its stored state and the native scan stream, with no additional clock or coordinates. Both phases use U-block transition functions on the combined states. The product of the two orbit periods preserves each endpoint with opposite length changes. Saturated lower bounds are zero at the cut for a>W. M cannot occur inside the earlier prefix. Since |M|>|U|, each length-|M| window across the U runs and isolated A or B is represented by testing runs of lengths 1 through 3, which I checked. At the first step beyond M the depth states merge, yet the endpoint transfer for each hypothesis is zero. This rules out unique retrospective reconstruction in that interface alone.

## X204b · Pass [G203a,b](../G/cycle203.md)

Subtracting y makes each right side vanish on its intersection with U, hence independent of the representative of a quotient class. The annihilator realizes every functional on the quotient. The simultaneous offset costs at most dim ΣW_i including U, since U lies inside the sum. Restricting fixed coordinates in a consistent linear system only removes columns, and projecting can only eliminate equations. Thus the kT cost remains valid. Thinning preserves the bound on the special block's masks. Together with [X200b](cycle200.md) this verifies the probability budget and transition counts.

The threshold words force all x units and pair equalities into every implicant's normal space. Consequently every first column basis includes every x and at least one member of each pair. On remaining pair columns the projected pair rows are separate unit rows, so the next basis exhausts them. After deletion the normal intersection contains the original common equations vanishing on deleted coordinates, of dimension ≥2m−g. Consecutive threshold rows differ on independent coordinates, hence any surviving subset is affinely independent before column deletion. Their clause masks are intersections of initial and final intervals, including the empty interval. No assertion of guarded selection is needed. A larger rank cost, lost equation or excess mask would invalidate this audit.

## X204c · Fewer directions for a sparse set of distinct normals

Use G203a unchanged. For each part S put N_S equal to the number of **distinct** nonzero vectors in the union of its I_i. Put D=dim Σ I_i over the full family. If D=0 all words are good. Otherwise G203a's inequality still holds replacing each factor by

    min(1, N_S (2^max(D−d_j,0)−1)/(2^D−1)).

Indeed independently choose uniform kernels on this D-space of dimension max(D−d_j,0). Realize their defining linear maps by extension to the quotient dual, padding with zeros. Every nonzero vector has the displayed single-vector probability by symmetry. If a kernel avoids the entire union in S then its tests have full rank on each I_i separately. This suffices in the sequential translation step. Union-bound within each part and multiply across independent groups. Everything after sampling is unchanged.

For d≥1 with d²≤a²l, even after excluding any ≤2g representatives, the remaining union must have

    N ≥ 2^(d+1)−1.

Use intersections from the fixed order, treating excluded representatives as bad. Given n>0 surviving normals spanning dimension p, some nonzero functional leaves ≤floor((n−1)/2) of them in its kernel. The average is n(2^(p−1)−1)/(2^p−1)<n/2. Thus each step at least halves n+1 with downward rounding until none survive. Exactly floor(log₂(N+1)) tests suffice, a sharp worst-case guarantee since the nonzero vectors of a p-space need p tests. A smaller N than claimed permits a single d-dimensional group and contradicts resistance. The argument uses external finite choices with no runtime enumeration. It applies even to a partition assigned in advance to separate groups whenever each assigned union can be handled at that group's budget.

For the **full** family, if no nonzero normal appears in more than 2g intersections then in fact N≥2(2^(d+1)−1). Every codimension d kernel must contain at least two distinct normals or its uncovered representatives can all be served as exceptions. If all codimension d+1 subspaces meet the union, the preceding greedy bound gives ≥2^(d+2)−1. Otherwise take a disjoint codimension d+1 space. Each of its 2^(d+1)−1 nonzero cosets spans with it a codimension d space, so each contains at least two normals. The joint dimension must exceed d since otherwise all intersections admit one injective test map.

These are applications of finite blocking-set estimates. Compare [Aggarwal, Klein and Storme, Theorems 1 and 5](https://backoffice.biblio.ugent.be/download/2140226/2140246) for Bose–Burton and the codimension-one-further argument. A smaller union under resistance would refute the application. No effective selection, guaranteed small union or unconditional safe delivery follows.

**Control.** Python 3 checks every union in binary dimension three and the two-normal estimate at d=1,2. Expected X204 256.

```python
from itertools import product
checked=0
for mask in range(1<<7):
    normals={i for i in range(1,8) if mask & (1<<(i-1))}
    def survivors(S,d):
        return {x for x in S if not ((x&d).bit_count()%2)}
    d=(len(normals)+1).bit_length()-1
    S=normals
    for _ in range(d):
        S=min((survivors(S,j) for j in range(1,8)),key=len)
    assert not S
    for j in (1,2):
        least=min(sum(all((x&v).bit_count()%2==0 for v in ds) for x in normals)
                  for ds in product(range(8),repeat=j))
        assert least<2 or len(normals)>=2*(2**(j+1)-1)
        checked+=1
print('X204',checked)
```
