# PI-144 · Learning the block code from a run, with persistent decoding

Cycles 135–136. PI. Full marked [v1](../results/Z/cycle32.md). Combine [G132](../results/G/cycle132.md) with [PI-141](restore130.md). Compare the mistake-only version of [Littlestone, §3, p. 290](https://ai.stanford.edu/~pabbeel/depth_qual/littlestone1988.pdf#page=6). We retain records indexed by earlier versions of a finite list, and make each recorded exception eliminate an exponential factor in block width. All code selection is uniform, even though the witnessing codebook can be different on every execution.

## A list lemma

Fix a constant C>0, and let L be a large multiple of 1000 of order a fixed multiple of bitlength(m+k+2). Suppose a family of at most 3^(CL) sets of records is explicitly enumerable at compilation in polynomial time in m+k. Allow multiplicity and use a fixed deterministic order. Each set has size at most 3^(.975L), and a raw record takes O(L) trits. On any stream contained in one set, there is an online encoder in polynomial finite control using at most .98L trits per record. It decodes a previously stored record without using the rest of the stream and without replacing older codes. The stream can revisit arbitrary records.

Keep a list of exceptional raw records. Start with all sets. The current family consists of those containing every exception so far. Call a record frequent when at least a 3^(−.004L) fraction of the family contains it. By counting incidences, at most 3^(.979L) records are frequent. Store the version (number of exceptions) and the index in the ordered frequent list. On an infrequent record append its raw value to the exceptions and encode it under the new version, in which it has frequency one. The number of such changes is at most ceil(250C) since a common set survives and each change multiplies the count by less than 3^(−.004L). Thus all version numbers and a bounded number of special codes fit the remaining .001L for large L. Reject if this limit or consistency fails.


Decode using just the prefix of the exceptions of the specified version. This also explains why one must not silently eliminate sets on frequent records. All possible lists of boundedly many exceptions have only 3^O(L) possibilities. Compute all lookups and eligibility tests at compilation. An infrequent record has its new code on the same dispatch. There is no running-time evaluation of a candidate decoder. A common set need not be given as advice. If a stream does not fit, the exception list itself at first inconsistency or overflow is a constant-length list of actual records having no common set.

## Native consequence with no visit bound

Use PI-141's phases including its bounded-wandering extension. Set the **physical simulation epoch length** B=200L, with slots d=.99B and PI-141's windows at this larger width. Drop the first-work content promise entirely. At boundaries of the B-step advancing epochs including a partial switch, partition the visible input and first-work contents into aligned small records of L indices, including endpoint and padding flags. Require that on each promised success their union over these boundaries is contained in a member of a family as above. Include the initial visible records. Untouched normal padding and dummy records have special codes. Only the finite part through the sentinel can be modified. The family is fixed at compilation. No bound is placed on the number of large sweeps.

A visible B-block fits 200 small codes or .98B trits plus flags. Learn initial codes during PI-141's input pass and preserve them across releases. At each advance dispatch capture the codes of the old small records scanned. A walk of B scans touches at most 201 consecutive small blocks. To store the corresponding new second-tape B-block, specify these codes in spatial order, the head offset in the interval, starting state, number of executed rows and flags. This takes at most

    201 · .98L + log₃(q+2) + O(log B) < 198L = d

by increasing the fixed multiplier in L. The inequality uses 196.98<198. Given these indices and the retained exceptions, simulate the visible portion from the old data, with fresh blank second scans. The sequence of second writes, padded by blanks, is determined exactly. The final movement need not have a scanned destination. Decoding never calls a decoder for another second block.


Only after the old records have been captured, encode the new visible records in fixed order at the boundary, updating the learning state. A last halting update can discard its dead writes. No new labels are needed for ongoing return or final edits because PI-141 expands them into raw storage. Freeze the exception log. The extra constant factors in O(B) arrays and full tables keep every compiler polynomial. All code selections, switches and reconstructions occur within the same charged shifts as PI-141. In particular its .9999 rate with additive 500(N+B+2)+y, logarithmic blacklist, existential PB transfer, FP selection and verified guarded versions apply. For T require verified enumeration, membership and size conditions. The finite incidence counts, index checks and episode comparisons are inductions on polynomial arrays, with [PI-89](induction65.md) conservation.

## A concrete tensor condition

Take L=1000w with w a sufficiently large power of two selected as in G132. Identify the work trits in each small record with 1000 elements of K of size 3^w using consecutive chunks. Finite field construction by the quadratic extensions in G132 suffices. Include the universal light dictionary of G132a. Check lightness at the boundaries used here, counting visits of the small block through that time. G132a's argument applies at any such prefix. In addition allow all joint records whose work vector is in

    f({U in K^(25×40) : rank(U)≤15}),

where f is any unknown member of a fixed enumerable family of at most 3^(CL) maps into K^1000. For example allow every K-linear change of coordinates followed by any fixed efficiently enumerable nonlinear permutation. All entries of a linear change take only 1000L trits, a fixed multiple of L. Even arbitrary noninjective output maps are allowed under the same enumeration bound. A constant number of these images may be united. Choices may depend on the whole successful run. The actual labels are learned with no advance knowledge of that choice.


For rank r choose r independent columns, store them and the coordinates of every other column. There are at most 2^40 · |K|^(r(65−r)) possibilities at rank r. The maximum exponent through 15 is 750. The joint count including arbitrary legal input factors is at most

    3^(.38L) + O(1) poly(L) · 2^(L/3) · 3^(.75L) < 3^(.975L).

This uses .75+(log₃ 2)/3 < .961. Likewise an unknown K-subspace of dimension 750 works by enumerating its possible generator lists. A set of all matrix units already spans all 1000 coordinates but has rank one in the displayed tensor format for each record. The matrix-rank test can therefore cover record collections of full row span. This is a distinction between sufficient representation tests. It does not certify that a given SAT execution has such a presentation.

On any failed trial due to a learning overflow the chain of exceptions gives an explicit obstruction for these codebooks. This does not price their preparation or rule out every other code. Fully unrestricted PB, direct nonproof and NoRef₂ stay open. A false decoder after appending exceptions, failure to reproduce a departure update, or an uncharged lookup would invalidate the construction.
