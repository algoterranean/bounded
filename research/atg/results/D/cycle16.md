# D16 · Independent audit of PI-18 and slow output positions

D, revision 1. I find the extension sound for the explicit uniformity and observation rules below. The last part strengthens the individual bit conclusion. Dependencies are [X14](../X/cycle14.md), [PI-16](../../proofs/criticality.md), [R12a](../R/cycle12.md) and [A12a](../A/cycle12.md). Model v1. No separation assumption, no claim concerning arbitrary FP selectors.

## Family and order of quantifiers

Fix a depth and a polynomial size bound for the initial padded output bits. Choose the physical layout with R12a's fixed regular controller and word device first. For all sufficiently large q the mirrored J-state prefix still has size Θ(q). Put the trie, short permutation routine and long data bank there. Shrink the bank's absolute fraction and the constant c in N=⌊c m²/w^C⌋ accordingly, with w=⌈log₂ m⌉. The short allocation is o(q). Only after the H+1 dispatch may the table count to N+1 by O(w)-bit sweeps. The O(nw) cost for n>H is o(n²). On n>N erase scratch, restore heads and enter the regular boot with no prior output. The inequality of R12a is only needed on this branch.

In the regular band every fixed physical row loading a word has its address determined by the prior device state and the submitted bit. For each fixed scan row the transition is public apart from the addressed data. The aligned suffix destination contains copied word bits at fixed positions. Thus an edit of a logical bank coordinate must update every mirror copy, and this costs only fixed wiring in the map to the physical description. Permutation destinations use one-hot row ORs. The physical description is still a constant-depth polynomial-size function of the logical variables. Choose the criticality parameters for this composed depth and size. The independent randomness resides in the logical banks. Treating the physical copies as independent would invalidate the argument.

I checked the source statements in [Hoza, Theorem 1](https://williamhoza.com/teaching/autumn2024-circuit-complexity/switching-lemma.pdf#page=1) and [Rossman, §1.4, PMM extension immediately after Theorem 1.6](https://eccc.weizmann.ac.il/report/2024/107/download/#page=6). The latter is the stated extension for full permutation matrices. The displayed theorem itself concerns sub-permutations. The chain length ⌊log* W⌋ in X14 grows unboundedly while respecting the stated range. The criticality estimate is applied after substituting all fixed parameters. The edited short hybrids must be evaluated on the rebuilt physical table. No extra selector-validity hypothesis on arbitrary inconsistent physical copies is needed.

Consequently for every selector correct on this entire family with the first 3N+1 zero-padded bits in the indicated circuit class, the family probability of n>N is ≥1−polylog(m)/m. The distribution may depend on the circuit bounds and q. The event is per selector and there is no union over selectors. The uniform runtime results below hold on **each** such long output. Constants and the minimum q may depend on the fixed implementing machines. No upper bound n=poly(m) is used for these runtime results.

## Sequential time and explicitly generated wires

Write L=⌈log₂(n+2)⌉ and G=⌈log₂(L+1)⌉. A fixed deterministic fresh multitape selector on the ordinary sequential code, blank work tapes and no advice takes

    Ω(n²/(L²G)) = Ω(m⁴/(w^(2C+2) log w))

in the sense of successive lower bounds on the long event. The second bound follows by comparing dyadic shells above N. A12a's lazy expansion works. More simply, here m=o(n), so serially retrieving *every* row once using full addresses costs O(m) and is absorbed. All rows include the correct destination width at dyadic endpoints. A padded output can be truncated using its unary delimiter and the maximum unary index in the extracted formula. Scanning an explicit padded output and extracting this pair costs at most its length times a logarithmic factor, or linear time with unary walks and a maximum marker. This extraction must be included if applying the bound to a circuit simulation.

Let V denote the number of wires. Require a single deterministic sequential generator producing from the length an explicit list of gates, connections and ordered output references in O((m+V) polylog m) time, with O(log m)-bit identifiers at polynomial sizes. Equivalently one may charge all input and output records in the size measure. At each of constantly many rounds, sort edges by source, merge with known values, then sort by destination and reduce the incoming values at ready gates. Maintain a known-value flag. A gate becomes known once every predecessor is known. This also works without supplied level numbers. Merge sorted references and restore the padded output order. On fixed multitapes, splitting consecutive runs and merging alternating tapes doubles run length each pass. There are O(log m) passes per sort at polynomial sizes, each using O(log m) time per ordinary record, with rewinds and counters contributing at most logarithmic factors. Fan-out copies are charged to the explicit edge list. This yields a single fresh implementation in O((m+V) polylog m).

Hence V=Ω(m⁴/polylog m) for all sufficiently large admissible lengths on which the generated circuits satisfy the hypotheses. In particular V≤m^(4−ε) on infinitely many such sizes is impossible for fixed ε>0. This conclusion would not follow from a nonuniform circuit, a free list of repeated outputs, a local connection predicate alone, or an arbitrary polynomial-time circuit generator.

## D16 · Sum and number of slow named bits

Take any one fixed fresh deterministic multitape evaluator of the **entire** padded selector on the code and a binary one-based bit index. It must implement the same output, including the tail outside the AC⁰ prefix. For each actual long output let I be the distinct positive indices occurring in F, r=|I| and T_i the evaluator time at index 2n+1+i. For all sufficiently large q on every such output,

    ∑_{i∈I} T_i = Ω(n²/(L²G)),
    max_{i∈I} T_i = Ω(n^(3/2)/(L²G)) = Ω(m³/polylog m).

A negation would give a fixed evaluator and arbitrarily small ratios along unbounded q. No single hard position independent of the table is asserted.

**Proof.** A trial receives F. Mark each named index by walking out and back along its unary occurrence on a separate tape. Mark the traversed span so the final sweep stops at its maximum. This costs O(n). Equivalently one could sort the index records. A long satisfiable formula must name at least one variable, and 3r(r+1)/2≤n by distinct unary costs. The assignment begins just after the 2n+1 prefix bits. Sweep to the maximum, using zero at unnamed positions and fresh evaluator calls on exactly the named positions. Indices can be maintained and copied in O(L) time each. The result still satisfies F and has exactly the required length. Framing it is linear. Even refreshing the entire code for each call costs O(mr), and clearing each used work span and restoring all heads costs at most linear in that call's time plus input length. The resulting R12a emitter takes

    O(nL + mr + ∑ T_i).

Here nL+mr=O(nL+n^(3/2))=o(n²/(L²G)). The empty-message lower bound implies the sum claim. Divide by r≤√n for the maximum.

**Stronger tail.** For each fixed rational 0<ε<1/2, more than ⌊(ε/2) log₂ n⌋ distinct named positions have T_i>⌊n^(3/2−ε)⌋ on every such long output at sufficiently large q. Also more than ⌊log₂ L⌋ have T_i>⌊n^(3/2)/L⁵⌋. The latter gives Ω(log log m) positions of cost Ω(m³/polylog m).

For either cutoff run the same evaluator with that timeout on every fresh call. Only on timeout consume one message bit giving the required value. The timeouts themselves identify the positions in increasing order. The message needs no address fields, and the correct message exists since the original output is fixed. A binary counter costs O(L) per simulated step. Fixed rational powers rounded down can be computed once by binary search and fixed integer powers in poly(L) time. For the first cutoff the frame time is O(n^(2−ε)L). If at most ⌊(ε/2) log₂ n⌋ calls time out then

    2^s(1+s)²(n+T) log₂(n+T+2) = O(n^(2−ε/2)L⁴) = o(n²/(LG)),

contrary to R12a. For the second cutoff T=O(n²/L⁴), and s≤⌊log₂ L⌋ makes the same left side O(n²G²/L²)=o(n²/(LG)). Both arguments use a fixed emitter per cutoff rule, and the threshold for q may depend on it. They concern the fresh bit interface, not a sum of charges inside one shared circuit evaluation.

**Scope and checks.** Analytical audit. Check mirrored edits, the delayed threshold scan, bit indices, reset costs, explicit output references and the message factor before combining the bounds. These estimates do not charge arbitrary persistent state or give a lower bound against unbounded polynomial degrees. A further question is whether many positions can be forced to approach the maximum lower bound without any extra logarithmic loss.
