# Z114 · The original table under prefix-dependent tags

Cycle 114, Z. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1, inclusive Q, arbitrary satisfying outputs. T is universal PV₁. Use [PI-128](../../proofs/price113.md)'s notation. No hardness assumption.

## Z114a · Independent review

I pass PI-128, including its verified guards. A replacement's lower bound concerns all missed positives through b. A replacement need not have a late success or fail on any tagged input. Distinct tags force distinct tagged words but one competitor's misses cannot be summed over tags.

* Complete marked widths increase strictly with state count. [Z110b](cycle110.md) applies because the least cap contains e. All calls have polynomial bounds at fixed r. A selector handles zero count. With PB alone a zero count gives an existential outside-list violation.
* Write u for an upper minimizer's cap. On a strict price decrease the lower price at u is at least the lower minimum, hence exceeds the upper price at u. The lower challenger therefore supplies more than the upper list size, or a batch. A strict count inequality again applies within the upper horizon at any smaller admissible cap for the same table. On a price tie the lower count at u is at least j. Comparing each returned word against H either detects an outside-list violation or proves that every word of H lies in the smaller interval. Compare formula words regardless of supplying assignments.
* The patch at a cheap error costs ≤s/(100k) extra states. The strict product inequality forces at least j errors there, too many to fit in H minus that word. A conflict instead gives k actual errors through b, exceeding H. The sentinel at L+2 belongs to overflow. At suffix offset zero the scan distinguishes ordinary data from the first virtual bit. Thus all reentries fit. Only shortened time strictly exceeding Q(N−h) is consistent with failure.
* A subsequent call may produce a batch even after initial production of the optimizer. PI-128 allows this. No completeness test of arbitrary sets is needed.

## Z114b · Common long prefixes or many prefixes for every tag

Conditional theorem submitted for review. Under PB, in place of a k-batch of e through a fixed polynomial in P, take the PI-128 data and also a list B of fewer than k witnessed errors of **e** through b+h. Under absence of that batch B is complete. Let C be the ≥k+1 tags among the original 2k that occur as suffixes of no member of B. Let p be e's state count.

Choose unary L≥0 and M≥1 with

    u = max(P, (ML+2)(L+h+4)p + kW(L)) ≤ U,
    d = D(s,j,u).

A record for tag t is a witnessed positive F, L<|F|≤b, such that e on Ft succeeds by Q(|F|+h) and even after deleting all stationary silent nonhalting updates its time exceeds Q(|F|). Group by the first L raw bits of F. Obtain one of the following finite certificates.

1. Distinct prefixes x with positive quotas a(x) summing to d. For each x and each t in C give a(x) different F in group x with records for t.
2. For each t in C give records at M distinct prefixes.

Thus either one L-bit prefix works for all clean tags or every clean tag admits M different prefixes. F may depend on t. A constant tag policy once per tag always gives d records per tag.

**Construction.** Run [PI-118](../../proofs/unknown95.md)'s initial search through b+h to obtain B or the batch. A supplied further error outside B gives the batch. Choose a default clean tag and fewer than M exceptional L-bit prefixes each assigned its own clean tag. On a source word of length ≤L use stationary-shortened e. On a longer word run it with the assigned virtual tag. Use PI-128's counter and suffix apparatus. Until overflow, keep a trie node for the exception prefixes, or a permanent default flag after leaving the trie. The node depth is the greatest data position so far inspected up to L. Advance it only on inspecting the next new position using the exact position counter, ignoring rereads and walls. On overflow all L bits have been scanned. Freeze the tag through every return. If overflow never occurs on a long word all tag simulations coincide up to that time. At most ML+2 values suffice, including root and default.

Patch every B entry of length ≤L in succession by [PI-127](../../proofs/merge112.md), skipping successes. An off-list simulation preserves the output stream update by update, freezing on halt, since a held halt is released silently. Thus at an unpatched word of length n≤L its emissions through update n+1 are still exactly those of shortened e. A conflict yields k errors of shortened e by [D94b](../D/cycle94.md), hence k of e. Otherwise total extra cost is ≤kW(L). All earlier gains persist.

Invoke the lower challenger on this table. A short miss is an outside-B error of e. Any longer miss F defeats the unpatched wrapper too. If e misses Ft, cleanliness gives the outside-B guard. Otherwise the exact simulation yields a record. Thus this policy yields d distinct records or a batch.

**Choosing the policy.** For each default independently maintain counts of different recorded F by prefix and tag, starting from zero. An unseen prefix uses the default. At every seen prefix choose a tag of smallest count. Stop with certificate 1 if the sum of minima reaches d, truncating quotas as needed. Stop this default with M groups when M different prefixes are seen. Every group was first seen under the default. Otherwise among the next d distinct records at least one is fresh since the selected cells previously held fewer than d records in total. Retain just one fresh record. Before stopping, each selected cell has count below d, so at most M·|C|·d additions suffice. If no default produced certificate 1, combine the outputs for certificate 2.

For L=0 and M>1 use only the empty prefix. The enlarged common batch horizon includes PI-118 and all challenger and conflict outputs. It remains polynomial because the adaptive records change only policies of bounded width. For unrestricted unary L,M one may first increase P polynomially to meet the cap condition. An externally correct FP selector gives the algorithms. A T-verified selector gives open checks by length induction on trie scans, patch histories and counts of distinct records with [PI-89](../../proofs/induction65.md) conservation. PB alone supplies existence. A failed trie invariant after a reversal, loss of a final emission, or stalled update below d would falsify the proof.

[D101a](../D/cycle101.md) treats a fixed tag per table. Here the policy chooses the tag from the source. Compare finite mistake bounds in [Online Learning, lecture 9](https://www.cs.umd.edu/~hanshao/848p/9-online.pdf#page=2). Only counting of discovered cells is used. No priority claim. Both outcomes still allow late successes everywhere demanded. PB ⇒ Many, direct nonproof and NoRef₂ remain open.
