# D368 · Contextual first-return certificates with immutable cut neighbourhoods

Cycle 368, D. Dependencies [D360](cycle360.md), [R350](../R/cycle350.md), [R358](../R/cycle358.md), [L305](../L/cycle305.md), [G359](../G/cycle359.md). Original native e, all 36 rows, true hidden work origins, physical clipped input moves, append-only output, inclusive Q(n)=(n+2)^2. This is a larger directly checkable **original-table trace guard** for the existing conditional fixed-D residual exclusion. It does not infer sparse residual support or replace D.

## 1. Symbol-aware work-profile graph and local patterns

Keep D360's checked work cap s and its finite complete native work profiles u (both capped arrays and actual head positions). A live profile and a scan symbol a now specify the exact edge u --(a,d)--> v, where d is the actual physical input displacement in {-1,0,+1}, including wall clipping. Both work actions are identical to the original 36-row table; terminal vertices have no successors. The original output action can be omitted, since neither its bit nor its accumulated length can ever influence later native rows. The graph has P ≤ poly(q(e)+s+2)3^{2(s+1)} profiles, with overflow checked even on terminal moves. Retain the least balanced relations B_+, B_- of D360, computed after forgetting a, for use only in the exterior of a local window.

Fix integer w≥1. A true cut of a raw native word separates cells r and r+1 (including cuts adjacent to either sentinel). Its radius-w pattern is the pair of lists of the first w symbols on each inward side:
     
    K_- = (symbol at r, symbol at r-1,...),
    K_+ = (symbol at r+1, symbol at r+2,...).

Each list includes the actual wall if reached, and then a special inactive placeholder to length w; the placeholder is not a symbol ever supplied to e. A valid pattern on the left contains only raw bits before an optional true left sentinel, with all later positions inactive, and likewise on the right for the true right sentinel. Every actual pattern is included in this explicitly enumerable family (at most 5^{2w} choices). A side whose full list ends with a data bit has an unknown exterior; its next physical cell could be another bit or the wall. A side containing its actual wall has no exterior. This includes n=0, where both first entries are true walls.

## 2. Contextual excursion graph, with exterior summarization

For a fixed pair K and a side sigma, make an interior graph with vertices (h,u), where h=0,...,w-1 is the geometric distance from the cut's arrival cell, restricted to the active prefix of that side's list, and u is a live work profile. The input symbol supplied to every row at distance h is the fixed actual-pattern symbol K_sigma[h]. The new distance on a physical displacement d is h+sigma*d. For each live-to-live edge whose new distance remains active and nonnegative, insert the corresponding interior edge. Stationary updates (including real wall clipping) are ordinary edges. A negative new distance is not an interior edge: it recrosses the cut.

At the interior outermost data position h=w-1 on a side with unknown exterior, add a macro edge from (h,u) to (h,z) precisely when:
1. the exact row on the known outermost symbol sends u inward by d=sigma to a live profile v;
2. (v,v') belongs to B_sigma; and
3. some actual-symbol edge v' --(a,-sigma)--> z returns from the first exterior position to h with live destination z.

No exterior macro is permitted at a known wall. The balanced relation in condition 2 is only an upper model of the exterior's unknown symbols; all visits to the *interior* are still checked against immutable symbols. The excursion to the next return from exterior starts at its first exterior cell, remains at nonnegative signed displacement relative to that cell, ends there, then returns. Hence the macro is justified for every real live exterior excursion, however often it visits the exterior cells. It cannot hide a terminal step and subsequently resume. Interior reachability can now be computed by ordinary finite graph closure, with wP vertices.

Construct the pattern-specific crossing graph C_K as follows. Its vertices (sigma,u) are possible post-crossing destinations on **the opposite side's known first symbol**, namely the edges of displacement sigma from the side -sigma at distance zero. Include terminal destinations. From a live vertex (sigma,u), insert

    (sigma,u) -> (-sigma,v)

if interior reachability connects (0,u) to some (0,z) on side sigma, followed by the exact row on K_sigma[0] returning across the cut with displacement -sigma and destination v. No terminal vertex can leave. Use reachability closure as a supplied certificate if desired; checking containment of identities and edges and transitivity suffices. The graph does not allow the known symbol of a position to change upon returning to that position or between excursions.

## 3. Correctness, monotone refinement and checked price

Consider a genuine native trace and one actual cut. Between consecutive crossings the head stays on a single side and returns to its arrival position before the last crossing row. Partition that time interval into maximal interior prefixes separated by excursions outside its window. Every interior row follows its actual known scan symbol and exact work profile. Every complete exterior excursion is represented by a macro of §2 through the balanced-path lemma; its first and last rows have the required physical moves, and its intervening live rows are covered by B_sigma. If a terminal row occurs before returning to the original cut, there is simply no subsequent crossing to represent. The last returning row, including a terminal accepting/rejecting crossing, is checked directly on the first pattern symbol. Thus **every actual consecutive pair of crossing vertices is an edge of C_K for that cut's one immutable pattern**. Timeout only truncates this path.

The first crossing of any cut is rightward. A rank on the reachable part of C_K from the set of all its rightward vertices, with values 1,...,c strictly increasing on every edge, therefore bounds the actual cut's total crossing count by c. Different patterns can have different ranks. If all enumerated patterns pass, the cap applies to every physical cut on every raw word, without any chosen D-response condition. A pattern containing a true left sentinel additionally permits a tighter start set: simulate the actual initial state/work profile from its known left-sentinel location within the left window until first crossing or halt. This portion cannot escape beyond the window away from the cut (real head clipping), and no unscanned raw symbol is used. If a complete profile plus position repeats before crossing, determinism forbids any future crossing; otherwise a finite first crossing yields a unique start vertex. This ignores expiry only in the safe direction (an actual timed trace might end earlier). The ordinary all-rightward start set works without this optional refinement.

With least B_sigma and exact graph reachability, each extension of a pattern to a larger window can only remove possible cross-graph edges (after identifying the same signed work profiles). In fact each path in the larger-window graph expands into an ordinary profile/displacement path inside the smaller window, using its same fixed known symbols. Its parts outside the smaller window have no requirement beyond the smaller balanced relation; cutting at the smaller boundary and using the balanced decomposition makes them valid smaller-window macros. For this argument expand exterior macros using their finite existence derivations from the least B_sigma. It follows that, using the all-rightward starting convention, if a smaller radius passes at c, any larger radius passes too: vertex arrival possibilities are identical at the unchanged first symbols, and reachable edges only disappear. Thus iterative refinement from radius 1 through a prebudgeted maximum w_max is a finite acquisition procedure for this guard, not for arbitrary residual support. A failure at every tested radius remains inconclusive about actual crossings.

For each radius, first compute D360's two balanced relations once, then build each pattern's at-most-wP interior graph, its macros by explicit profile loops, its reachability and crossing ranks. A fixed polynomial in w+P bounds per-pattern computation and data. Total representation and verification charge is

    5^{2w} poly(w+P+2),

with an extra factor at most w_max for testing all radii. Thus for s,w_max=O(log(charged size+2)) this remains ordinary polynomial. As in D360/R350, c must remain a fixed ordinary constant for the downstream residual automaton's polynomial bound. Large finite rank is not by itself a suitable result.

## 4. Strict improvement on D360: immutable bit versus symbol reselection

Construct a legal e with origin state S and four live states C0,C1,B0,B1. Each transition copies both scanned ternary work symbols, holds both work heads fixed and emits nothing. S on the left sentinel moves right to C0; its other rows reject/stay. On data bits:
* C0 on bit 0 moves right to B0; on bit 1 rejects/stays.
* C1 on bit 1 moves right to B1; on bit 0 rejects/stays.
* B0 on either data bit moves left to C1.
* B1 on either data bit moves left to C0.

All four C/B states reject/stay on either sentinel. Fill every legal row; the cap s=0 passes. D360's unconstrained graph has the reachable cycle

    (+,B0) -> (-,C1) -> (+,B1) -> (-,C0) -> (+,B0).

It cannot certify any finite rank because it can supply different successive bits on the very same left-hand cell. On an actual cut, however, if its left cell is bit 0, B0 is the only C-origin rightward arrival; returning via C1 cannot cross right again because its required left bit is 1. For left bit 1 exchange the roles of C0 and C1. If the right cell is a wall there is no return. At the left-sentinel cut the only rightward arrival is C0 from S; there is no later leftward recross from C0, since any departure to the right via a C row is followed by a return from a B row to that same position, and the next C row either rejects or departs right. Thus the radius-one contextual graph passes with c=2. An actual word beginning with data 0 and at least one more data bit attains two crossings at its first data-data cut. In particular the gain is not merely a larger polynomial bound: a concrete graph cycle has become finitely rankable because repeated visits must use the same real symbol.

This rejecting native table deliberately has huge genuine positive residual support. It is a strict trace-guard example only, and not evidence for a favorable fixed-D coverage theorem.

## 5. Exact fixed-D and bounded verification use

Use the original normalized query and original fixed verified D of L305/R327, with the same success-preserving C(e), prebudgeted blacklist, width and horizon H, and inherited batch demand 2(k+t); under L2 alone use its original one-pair transformation. The new cut certificate is checked on exactly the original source e, independently of the monitor and without supplying any pattern or certificate to D. No new selector, query exponent, horizon enlargement or syntactic assumption on its returned word is introduced. If work closure and the contextual ranks pass, the original-e crossing-cap requirement of R350 is certified even when D360 fails. If R350's independent finite upper-support count certificate also passes, its original pullback and counted exclusion then force an honest F decision or k canonical width misses from the actual D response. Nothing is claimed when that upper-support certificate fails; in particular bounded crossings do not make the off-width population sparse.

For a supplied concrete residual trace through H, derive its cut patterns by scanning the supplied raw word, then split each inter-crossing path by the actual geometric window positions. Check every interior edge and every exterior first-return macro with the real profile records. Decompose balanced exterior subtraces by matching inward/outward moves and zero steps as in D360. The explicit finite relation closure and rank inequalities certify c-crossing boundedness by the same polynomial incidence/path argument in R342/R350. All arrays (including actual Q(H) rows and the independent certificate) have charged polynomial bounds; they never need to be transmitted as a changed query to D. This is an externally justified finite EF-style guard with paper-level proof verifications, not a Lean formalization of the whole selector or an unguarded PV_1 theorem.

The result does not establish cap certificates for every actual e, nor arbitrary residual support acquisition, P≠NP ⇒ PV_1 nonproof, or NoRef_2. Its contribution is removing one specific false-cycle mechanism of the previous table check—forgetting immutable raw symbols for repeated near-cut excursions—while retaining exterior abstraction, actual original work actions, and exact physical clock semantics.

Finite controls [context368.py](../../experiments/context368.py) verify the immutable-pattern crossing graph against 2,520 actual serialized native traces, 10,028 crossing records, and 980 explicit radius-refinement comparisons in the fixed-seed run; the strict example has an unconstrained cycle, contextual rank two, and an actual cut attaining two. The tests also include arbitrary work writes at stationary heads and do not implement the downstream D dialogue.
