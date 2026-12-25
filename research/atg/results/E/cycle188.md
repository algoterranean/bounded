# E188 · Verified Horn execution and clause choices with separate backdoors

Cycle 188, E for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive square and arbitrary verifying output. External arguments, no hardness assumption or priority claim.

## E188a · Independent audit of [R185a,b](../R/cycle185.md)

Independently verified mathematical result. I pass both arguments with the following implementation details. A stale upper or lower premise bit, a repeated expensive transfer beyond the weighted count, a hidden wall test or a lost final-update success would refute this audit.

* Every level represents a fixed set of occurrences. On a downward test, the lower summary incorporates all changes below because each such change required an upward pass through this edge. The higher summaries incorporate a consecutive descent without a change, starting at the global top. A clause whose top is below that keeps upper=true there. Adjacent summary records bridge empty intervals. A change detected in the variable sort forces a fresh name, even for repeated heads or proposals. Recompute local bits before ascending. A no-change descent ending at zero has tested all heads since the last change. Verify headless clauses against this least model.
* A second descending test at j requires an intervening change at h≤j. A second upward visit at j has the same charge. There are at most 2^(j+1)−1 possible fresh names at those levels. Count a constant number of local operations per visit, including recomputation. Pair sorts have combined length O((a_j+a_(j+1))w) cells. Charge them to both adjacent levels using the same visit bound. The factor two between weights is harmless. Summing summary weights for a clause through its highest level costs less than twice its largest name. Thus all local volume before field costs is O(n+1).
* Keep a written base delimiter on each tape. On initial construction no local sort has started. If an empty residual clause fails halfway, rewind the partly written run by its already completed delimiter count, then reset at base. Tape two still has its counted scratch extent. For a pair sort shift the second segment one cell left through its end delimiter, leaving the original exterior intact. Use the new temporary end on tape one and explicitly write both tape-two markers. An empty segment has adjacent markers, detected on first advance. A key-bit test can walk out and back inside its record using only fixed-width counters. Rewind within marked bounds. Stable radix passes sort by the composite key. For the transmission put the two summaries first in each clause by using the summary flag more significant than the level. Compare adjacent identifiers by bit shuttles. Restore first by sorting on level alone, then moving the right run including its temporary end one cell right, copying right to left. If a run is empty insert the boundary at the corresponding end. No neighboring records change. Return tape two to its local start before navigating together by tape-one displacements. Arbitrary old tape-two delimiters outside scratch never determine motion. Each operation fits O((a+1)w³) including shuttles, radix passes and restored delimiters. Final global compaction, verification and output likewise fit the claimed O((n+1)w⁵). Recompute the original maximum even when its name disappeared. A trial verifying no model emits nothing. All destructive resets occur only after release.
* Under reversals a completed literal crossing from either side gives its sign and full name classification. An early excursion back to the entry side contributes nothing. On complete clause traversals from the opening the large-name count is signed, while the small-name set can retain every visited positive even after retreat. Both give the required final information. A prefix emission before the physical wall is a pre-wall logical emission, so an incompatible or excess prefix gives the extension batch. The reserve of [R178a](../R/cycle178.md) pays even the accepting action.

## E188b · Exact branch products with word-dependent X

Conditional theorem extending the PI proposal. Assume PB, the protected R178a outcome and its enlarged cutoff, and preprinted length ≤p on all long listed words. Choose one polynomial-size unary sign convention. Let g=a·bitlength(u) for fixed positive a on the initial parameter sum, and P=2^g. Allow each long listed F its **own** X_F⊆[p] of size at most g. On a clause C let S(C) be its set of distinct positive names ≤p and h(C) the number of positive **occurrences** above p in that convention. Put

    d_X(C) = max(1, |S(C) minus X| + h(C)).

If each long listed F has product of d_(X_F)(C) over its clauses ≤P, obtain k genuine misses through one polynomial horizon. The PI bound Σ ceil(log₂ max(1,c_C))≤g, where c_C counts all positive occurrences outside X, suffices since each d_X(C)≤max(1,c_C). The theorem also includes [R185b](../R/cycle185.md) with repeated small heads. A missing listed passage or an off-list positive released without a solvable trial refutes the claim.

**Local dictionary.** On each completed clause crossing from either side compute S and h. Follow [R120a](../R/cycle120.md) for token passages, using a fresh accumulator at entry and discarding on retreat through that same boundary. Union the small positive names on completed literal passages away from the entry side. This represents a prefix or suffix already explored, since access is contiguous. Count large positive occurrences by signed passages relative to that side. At literal boundaries this count lies between zero and h. Overflow above P, or a missing dictionary entry, disables release.

Include all small-name sets of all literal prefixes and suffixes on the long list. In a listed clause with d_(X_F)=1 these sets lie among subsets of X_F extended by at most one small name, at most (p+1)2^g possibilities per F in total. There are at most g exceptional clauses on F, each with at most g+P distinct small positives, hence at most 2(g+P+1) different directed prefix or suffix sets per clause by inclusion. Thus both local registers have polynomial budgets.

**Global dictionary.** Take the menu of at most k chosen X values. Start a product at one for each X. On a complete forward clause passage multiply each live product by d_X(C), killing its coordinate permanently on overflow above P. On a complete backward passage divide each surviving product exactly by d_X(C). A same-side return changes nothing. At any clause boundary each survivor gives the product of the prefix to its left. Dead coordinates exceeded the cap at some prefix and cannot describe a final admissible product. At the wall require at least one survivor, the prefix length gate and the R178a gate. This test remains sound on arbitrary positives.

There is no Cartesian product of k registers. On a listed word at current boundary i and largest ever reached boundary j, the vector consists of prefix values at i with coordinates killed precisely when their prefix at j exceeds P. Each capped coordinate along the straight reading changes at most g+1 times including death. Hence at most (1+k(g+1))² vectors per word suffice, obtained from pairs of changes in that straight reading. Store their union as a finite dictionary. Every lookup performs the actual vector operation, disabling on a missing result. The moving head's complete clause passages form a nearest-neighbor walk on boundaries, so listed paths remain covered despite arbitrary reversals.

**After release.** Select one surviving X. Enumerate assignments to X and indices 0 through P−1. On each forward construction pass reset to the chosen index. At each clause take remainder modulo d_X(C) and replace the running quotient by integer division. Order the options by increasing small positive name outside X, then by large positive occurrence in input order. Keep only the chosen positive option outside X, with no selection if there are none. All negatives outside X stay. Simplify the X literals by the trial. This strengthening is Horn. Any model of the original word satisfies at least one such strengthening by choosing a true positive whenever the other retained literals fail. Every option tuple occurs by mixed radix, including clauses later discarded. Conversely every resulting model verifies the original.

Use a first traversal per clause to compute its options, a second to determine the surviving maximum and simplification, and a third if needed for incidences. Return to the opening between traversals. Precompile option and division lookups on bounded registers. Keep repeated selected small heads or retain just the first. Keep the original v for output. Use R185a with at most P² trials and the agreed prefix. This works even when every possible assignment to X is infeasible except the last. The case of no long entries needs only the short patch. Charge all extra traversals and resets in r=K P²(w+1)⁵ with sufficiently large fixed K, w=bitlength(b+2), before choosing B as in R185b. The clause serial stays on a work tape as in R185a. Both dictionaries and the fixed products of phase, menu, local option and trial indices fit polynomially many states in the initial parameters plus w, including all 36 rows, widths, shifted halts and marker. Offline construction charges the complete listed words and supplied choices. Under no batch every served positive through b therefore succeeds. The scout protects other successes. The [D94a](../D/cycle94.md) short patch and [PI-118](../../proofs/unknown95.md) complete the argument under PB.

**Refinement for one common X.** In this case it suffices that for each assignment β of X the product omitting every clause made true by β on X is ≤P. A counterexample would lose a live β or a needed local mask. Store the positive and negative sets on X by union, giving at most 4^g possibilities. Use one product coordinate per β, factor one on an omitted clause. Require every coordinate live at the wall. Apply the same vector bound with 2^g coordinates. The local dictionary includes prefixes and suffixes only for clauses needed under at least one β. At most g·2^g of these clauses per listed word have factor greater than one for some β. Scan all clauses with a temporary overflow flag on a missing set or large count above P. Retain the separate X flags even during overflow. Discard overflow on same-side exit, or at completion if every β omits the clause. Otherwise disable release. Every needed traversal on listed words fits. At mixed-radix decoding use factor one on each omitted clause of the current trial, leaving the same P² bound. For instance two clauses with opposite guards on a single variable of X and P positive alternatives each outside X can have full product P² and every surviving product P.

Compare [Z184b](../Z/cycle184.md)'s idempotent edge masks and [Gaspers et al., p. 3](https://cgi.cse.unsw.edu.au/~sergeg/papers/GaspersMOSZ14.pdf#page=3) on strong backdoors. Here repeated clauses can multiply costs, requiring actual backward divisions. The parent tensor plan §200 also uses mixed radix with a polynomial product budget. None supplies the charged wall test. Finding the choices uniformly, handling unlimited copies of large heads, removing the prefix gate and guaranteeing the protected scout remain open. No verified selector or independence implication follows.

**Control.** Python 3 exhausts abstract products across three clauses for two competing coordinates and arbitrary reversals by finite state reachability. It checks the two-boundary compression, separate from tape realization. Expected E188 7290.

```python
from itertools import product
P=4
checks=0
for data in product(range(1,4),repeat=6):
    rows=list(zip(data[::2],data[1::2]))
    pref=[(1,1)]
    for row in rows:
        pref.append(tuple(a*b for a,b in zip(pref[-1],row)))
    todo=[(0,0,(1,1))]
    seen=set()
    while todo:
        i,j,v=todo.pop()
        if (i,j,v) in seen: continue
        seen.add((i,j,v))
        assert v==tuple(a if b<=P else 0 for a,b in zip(pref[i],pref[j]))
        if i>0:
            assert all(a%b==0 for a,b in zip(v,rows[i-1]))
            todo.append((i-1,j,tuple(a//b for a,b in zip(v,rows[i-1]))))
        if i<3:
            z=tuple(a*b if a*b<=P else 0 for a,b in zip(v,rows[i]))
            todo.append((i+1,max(i+1,j),z))
        checks+=1
assert checks==7290
print("E188",checks)
```
