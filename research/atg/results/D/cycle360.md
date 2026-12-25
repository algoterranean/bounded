# D360 · Original-table first-return crossing certificate without global sweep phases

Cycle 360, D. Dependencies [R342](../R/cycle342.md), [R350](../R/cycle350.md), [L305](../L/cycle305.md), [D352](cycle352.md). Native marked v1: all 36 rows, both actual ternary work tapes and their true hidden origins, clipped physical input moves, append-only output and inclusive Q(n)=(n+2)^2. We certify a new sufficient **table-level crossing guard**, not a lower bound or an independent source of a favorable D reply.

## 1. Finite exact work profiles and a conservative displacement alphabet

Given original e and work-cell cap s, use R342's checked closure of its possible work profiles under every one of the four raw scan symbols. A live profile u consists of the native live state, both complete capped work arrays (cells 0,...,s), and both actual work-head coordinates. The closure includes the genuine start profile (both heads at true origin, both arrays blank). On each input symbol take exactly e's row using the trits recorded at the real heads, perform its real writes and origin-clipped work moves, and reject the cap certificate if either tape can overflow, even by a terminal action. No special origin symbol is supplied to e.

Form a labelled finite graph with these profiles and terminal profiles/sinks. Each live profile and possible input symbol has an edge u -d-> v where d belongs to {-1,0,+1} and is the actual input displacement under that scan: clipping a left request on scan left sentinel, or a right request on scan right sentinel, makes d=0. On a bit scan neither request clips. The two work updates and new state are exact; collapse terminal work data if desired only after the separately checked cap test. Terminal profiles have no outgoing edges. We omit output from profile information deliberately: it is append-only, not scanned, and cannot affect native transitions. This is not a replacement machine. It overapproximates spatial symbol coherence because the graph can choose successive scan symbols independently. Every actual native row, including the final timed/halting row, projects to an edge with its real displacement.

Let P be the number of profiles. P ≤ poly(q(e)+s+2) 3^{2(s+1)}. Graph construction is polynomial in P and charged table length. Work cap s=O(log(charged size+2)) suffices for polynomial size, as in R342.

## 2. Balanced local excursion relation

For each side orientation sigma in {+1,-1}, compute a relation B_sigma on **live** profiles by least fixed-point closure:
* (u,u) belongs to B_sigma;
* any zero-displacement live-to-live edge belongs to B_sigma;
* if (u,v),(v,w) belong, add (u,w);
* if u -sigma-> v and w -(-sigma)-> z are live-to-live edges and (v,w) belongs, add (u,z).

Here sigma=+1 is an excursion in the right half of a cut; sigma=-1 is an excursion in the left half. Induction on the closure derivation proves that each related pair has a path of total displacement zero whose partial signed displacements are nonnegative, with all intermediate profiles live. Conversely any such finite path decomposes at its first zero step or at the matching return to zero after its first inward step; recursively treating the enclosed path and remaining suffix gives inclusion in B_sigma. This is the ordinary balanced-word decomposition applied to actual one-cell displacements, and it explicitly allows arbitrarily many zero steps.

Compute either relation by saturation: at most P² insertions, each obtained by ordinary finite loops over at most four profiles; therefore polynomial time. A supplied relation is also a valid **upper** certificate if it contains the identities and zero edges and is closed under the two displayed operations; leastness need not be verified to establish a bound. Such oversets may be too coarse, but cannot omit an actual excursion. No enumeration of length-Q walks is necessary for obtaining the table-level guard.

## 3. First-return graph and bound on every actual cut

Create directed vertices (sigma,u) whenever u is a possible post-row destination of some graph edge of physical input displacement sigma (including terminal destinations). From a live vertex (sigma,u) add

    (sigma,u) -> (-sigma,v)

if there is a live w with (u,w) in B_sigma and an edge w -(-sigma)-> v. There are no edges out of terminal vertices. This graph depends only on original e and the work cap, not on the raw width, the cut index, canonical padding, or the response of D.

Fix any actual raw word and any cut between adjacent physical input cells (including the cuts next to true sentinels). Its first crossing is rightward because the head starts at the left sentinel. Between two consecutive crossings of that cut, the head stays wholly on the side of the first crossing; coordinates measured inward from the arrival cell form a nonnegative walk. Before the row that crosses back, the head is at the arrival-cell coordinate (distance zero), and all these intermediate rows were live. Their projected profile pair belongs to B_sigma by §2. The return-crossing row supplies exactly the required labelled edge, including the case in which it halts. Thus the chronological successive post-crossing vertices of that actual cut constitute a directed path in the constructed graph. This reasoning uses actual positions and real clipping, not requested directions alone. The clock can interrupt the path but cannot introduce an additional edge.

It follows that a certified rank in {1,...,c} on all vertices reachable from a rightward vertex, strictly increasing along every edge of that reachable graph, proves that **every actual cut on every width is crossed at most c times**. The first rightward vertex counts as one crossing. Reachability may be computed by plain BFS from all rightward vertices (an overapproximation of possible first crossings); alternatively supply a closed reachable-set superset and the rank. For a finite DAG the maximum path-vertex count produces the minimal such bound on this reachable graph. Any directed cycle or path longer than c fails this sufficient test. A failed test does not establish an actual large-crossing trace, since input symbols need not be spatially coherent in the upper graph.

The construction/testing price is polynomial in P. For the application to R350 the resulting c must still be a fixed ordinary constant: its residual automaton has exponent O(c+r+1). A graph merely finite and acyclic with height growing in q is not enough to claim a polynomial R350 certificate.

## 4. Strict extension over global phase checks

Consider the following genuine native read-only-work table. It starts with a separate state S which on the actual left sentinel moves right into state A. In A,B,C on either raw data bit, perform:

    A -> B  move R
    B -> C  move R
    C -> A  move L.

On either sentinel in A,B,C, reject and stay; all unused S scan rows reject and stay. Every row copies its two scanned work symbols, keeps both work heads fixed and emits nothing. All 36 rows are legal; work cap zero passes. On arbitrarily long data regions this machine has arbitrarily many direction reversals. The phase certificate of R342 cannot pass, regardless of its proposed finite number of phases: the nonterminal SCC A,B,C would have to lie in one nondecreasing phase, yet has two right-directed and one left-directed row.

For our first-return graph the only rightward live arrivals are A (from S), B (from A), C (from B). The only leftward live arrival is A (from C). A right-side arrival C can immediately recross to (-,A); a left-side arrival A immediately recrosses to (+,B). There is no other return possibility: from right-side A or B the periodic R,R,L trajectory never goes below its arrival coordinate; any wall encountered halts without another crossing. Thus the longest path is

    (+,C) -> (-,A) -> (+,B).

The guard passes at c=3, and ordinary long input realizes three crossings of an interior cut. This example is a rejecting machine, so its positive residual support is huge; it emphatically does **not** pass a small-support certificate. It demonstrates only the strict gain in trace guard coverage for original e. The gain is independent of the input length.

## 5. Application to the original fixed verified D

Use the original e in the original L305/R327 changed query and pullback, with the prechosen monitor C(e), blacklist B, batch demand and unary response horizon H. Do not add this relation, rank or automaton to the query to D, and do not redefine its fixed exponent. The first-return certificate is a separate verified guard on exactly the same original e used by R350. Its implication supplies R350's universal physical cut-crossing cap c even if the global phase certificate fails. Together with the checked work closure and a passing R350 finite upper-support count certificate, every actual pulled-back off-width residual error is included in that automaton. R350's exact batch-count contradiction then forces the unchanged actual D branch to an honest F decision or k canonical width misses. With the L2-only hypothesis use its original one-pair transformation; no Batch implication is asserted. No selector membership condition, high-name restriction, replacement of D, post-response widening of H, or favorably chosen witness is used.

For the bounded EF implication, given a genuine chronological trace through the prechosen horizon H, compute the displacement list from its actual successive head positions (including final displacement). For each actual cut, scan the ordered crossing times. For each intervening excursion, compute a balanced decomposition by a bounded stack of matching inward/outward steps, or recursive scans for the first return, with zero steps explicit. This has polynomial charge in Q(H). The supplied relation closure gives each balanced subpath membership by induction on its decomposition, and the actual reason for the return edge is an explicit finite profile-index check. The supplied increasing rank consequently excludes c+1 actual crossings. All arrays have size polynomial in H and P for fixed c and are checked in the same inherited bounded chronological proof convention as R342/R350. The guard thus has an explicit proof price and is not an unverified behavioral assumption. This is paper-level verification, not an unguarded PV_1 proof or a Lean formalization.

The remaining hard premise is still the actual finite residual support certificate (or its corresponding internal semantic fact). Neither a rank certificate nor work closure forces such support, as the rejecting example shows. D360 does not prove P≠NP ⇒ either guard, actual residual sparsity, any favorable response, arbitrary-width coverage, or either central independence implication. It removes a genuine structural restriction from the previously proved conditional implication: bounded returns across each cut need not arise from a bounded number of globally directed sweeps.

Finite control [returns360.py](../../experiments/returns360.py) constructs the two live balanced relations and first-return graph from actual serialized tables with work cap zero, checks every pair of consecutive physical cut crossings from actual runs, checks the rank bound on passing examples, and verifies both rank three and attained cut count three for the recurrent sweep. It includes arbitrary work writes at the stationary work heads and clipped wall moves. This tests the graph projection and certificate, not the full D response or R350 automaton.
