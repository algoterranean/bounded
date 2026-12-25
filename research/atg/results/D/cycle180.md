# D180 · Solve the actual triggered core after releasing the tapes

Cycle 180, D for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), standard [v1](../Z/cycle32.md), inclusive square and any satisfying assignment. External conditional theorems. No priority claim.

## D180a · A dense class with no answer list bound

Assume PB. Take e, unary k,p,q≥1, u=m+k+p+q+2, and any fixed positive integer a. Use the common list and polynomial horizon of [R178](../R/cycle178.md), with the increased reserve below. Obtain k genuine misses, a scout obstruction there, or the following restriction on the long listed **misses**.

For every X⊆[p] of size ≤a·bitlength(u), every fixed reversal of truth conventions on [p], and every Boolean row y on q residues, some long listed word has a clause escaping **both** tests.

1. Every name lies in [p] and there is at most one distinct positive name outside X in the chosen convention.
2. Some literal on i>p with i mod q different from (p+1) mod q is true at y[i mod q].

Thus a common choice covering every clause gives the full k on the protected branch, regardless of how many different assignments these words require, the number of distinct names or the maximum name. An instance admitting this cover but no batch or scout obstruction at any polynomial horizon refutes the theorem. Test 1 is a syntactic sufficient condition for a strong Horn backdoor. Compare [Gaspers et al., p. 3](https://cgi.cse.unsw.edu.au/~sergeg/papers/GaspersMOSZ14.pdf#page=3) and [R93](../R/cycle93.md). The choice is existential after B. Only the size budget precedes B.

**Gate.** Apply [R120a](../R/cycle120.md) to the scout's physical walk through its first right scan. Use a signed stroke residue mod q and a threshold p. For the threshold latch overflow for this literal on ever reaching p+1 strokes, since a subsequent return cannot shorten the actual run. Below overflow count exactly on signed crossings. During a clause keep the first eligible positive name and flag distinct further ones. Also flag a name above p and a tail hit in test 2. These summaries ignore repeated literal visits. Reject service permanently on a completed clause failing both tests. First complete crossings suffice. Require R178's reserve gate and preprinted length ℓ≤p, counted with saturation. All other inputs continue the scout without delay.

On any passing positive, the actual clauses of type 1 have a model by restriction. **Every** such model can be completed with y on the tail and either bit at p+1 when present, regardless of the other clauses. Without the batch, each physical pre-wall emission agrees with every satisfying assignment by [A167b](../A/cycle167.md). Thus even on listed words the length gate cannot exclude a covered entry. In particular, an output beyond the maximum or at the free coordinate gives opposing unit extensions. The output before release can be kept without storing its content.

**Solve at release.** Start on the pending wall action. Discard work contents. Try all assignments of X, simplifying type 1 clauses under each. Start other variables false in the chosen convention. On each forward pass whenever all negative premises are true (their negative literals false) and the clause has not been satisfied by X, derive its positive head if present. Use p such passes and a final verification pass. Recompute clause type on each pass and act only at the close. Derivations are forced under the trial. Each changing pass adds a name, so a model when possible passes the final check. This is the elementary Horn closure of [E104b](../E/cycle104.md), cf. [Dowling and Gallier, abstract](https://www.sciencedirect.com/science/article/pii/0743106684900141). Here a new model is computed on the actual unlisted input without guessing a listed model. Invert any convention changes. Measure the true maximum v during a full forward pass. Issue positions ℓ+1 through v from the model and y, then accept, including silent acceptance if none. This preserves every old success through b on which service fires. No unsuccessful check has to restore a suspended computation.

**Budget.** Let s=p+q+bitlength(b+2)+u+10. One adequate R178 parameter is r=10⁶·2^g·s⁵, where g=a·bitlength(u). To see the margin, reserve 10s cells to the right from the current head on one tape, initializing by a counted right sweep and return with no test of origin. Leave the other tape fixed with identical rewrites. Store the p model bits and at most five bitlength(b+2)-bit registers for run, maximum, output index and scratch. Trial index and bounded addresses are control data. Stationary input suffices while reading or writing a bit by an excursion from base and back (≤21s actions). Increment, compare, zero and copy by low-first loops or reverse comparison, at most 100s such accesses per raw token including sign and clause decisions. Pay also n+1 moves back left from the right wall before each forward pass and n+1 right, resets per trial, and at most n+1 output iterations with the same access bound. These total below r(n+1) including launch and final acceptance. R178 pays even 2r(n+1)+n+2. No head moves below its starting cell on the released tape.

All finite products have fixed arity and polynomial size in u+bitlength(b+2), including all guesses of X **values for fixed X**, both shifted halts, 36 rows, widths and marker. The R178 radius and cutoff may use bitlength(b+2) since PB absorbs this dependence before B is chosen. Precomputation charges all supplied data. The outside [D94a](cycle94.md) short patch and [PI-118](../../proofs/unknown95.md) guard now contradict a PB reply under no batch. Given a cover this also works with an FP first selector and the existing guards. No internal proof or automatic FP search for the cover is asserted.

## D180b · A quantitative obstruction on the same list

For fixed X and convention, take every clause failing test 1 across the list, keep just its eligible tail literals, identify residues, discard tautologies and remove duplicates within clauses and among resulting clauses. The remaining quotient CNF must be unsatisfiable outside the other outcomes. Hence, writing w(C) for the number of distinct residues of C,

    Σ_C 2^(−w(C)) ≥ 1.

Indeed a uniform Boolean y falsifies C with probability 2^(−w(C)). If the sum is smaller one can fix bits by minimizing conditional expectation as in [Vigoda, Lecture 8 §8.1](https://sites.cs.ucsb.edu/~vigoda/6550/Notes/Lec8.pdf), using exact q-bit denominator exponents. Thus width at least bitlength(kb+1) throughout suffices. An empty projection can account for the entire bound, e.g. a unit on p+1. This is a real limitation. The common-row observation came from PI. The added contribution is the independent core solver and the free-coordinate test. Unlike [R137b](../R/cycle137.md) no later return of the original computation is needed. The parent fixed-clock note §6 uses padding, absent here. Next remove common X or allow narrow constraints coupling the two parts. Neither independence implication follows.

**Control.** Python 3 checks Horn trials with one fixed variable on triples of small clauses. Expected D180 24334.

```python
from itertools import product
clauses=[x for x in product((-1,0,1),repeat=3)
         if any(x) and not (x[1]==x[2]==1)]
def sat(c,a):
    return any(z and (z==1)==bool(b) for z,b in zip(c,a))
count=0
for cs in product(clauses,repeat=3):
    for x in (0,1):
        a=[x,0,0]
        for _ in range(2):
            for c in cs:
                if not sat(c,a):
                    for i in (1,2):
                        if c[i]==1: a[i]=1
        assert all(sat(c,a) for c in cs)==any(
            all(sat(c,(x,)+v) for c in cs) for v in product((0,1),repeat=2))
        count+=1
print('D180',count)
```
