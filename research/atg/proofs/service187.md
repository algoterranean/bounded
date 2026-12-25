# PI-160 · A common set of genuine failures with quantitative amplification

Cycles 178–189, PI with X, G and D. Conditional paper theorem. Full marked [v1](../results/Z/cycle32.md), inclusive square, any satisfying answer. Combines [R178](../results/R/cycle178.md), [A181](../results/A/cycle181.md), [G179](../results/G/cycle179.md), [X182](../results/X/cycle182.md), [PI-159](affine187.md) and [PI-156](residue171.md). There is no periodicity requirement on the original answers.

## Ordered alternatives

Assume PB. Fix positive integers a,d and fixed polynomial budgets as below. For any valid e of marked length m, unary k≥2, J,T≥1, L≥0 and any further unary resources, put u=m+k+J+T+L+2 plus those resources, g=a·bitlength(u). In one polynomial horizon get one of the following.

1. There are k witnessed genuine errors of e with distinct formula words. For k=1 use PB.
2. There is a probe obstruction of A181b, with the static success alternatives of R178a. The exact-position loss here need not have the target time.
3. One long listed miss has no affine implicant of rank ≤T. In particular it has no partial assignment on T names guaranteeing satisfaction. Merely counting many different names does not prove this outcome.
4. On a protected scout, the following conclusions hold simultaneously. On the same long list B⁺ choose any one implicant of rank ≤T per word. Take h=bitlength(b+2)+1 rounds as in PI-159 and a common prime ρ separating the union of the selected A sets and [1,T]. Write δ_F for the corresponding projected codimension. Fix any bank of at most k periodic rows of this period covering B⁺, and designate one verifying row per word. There is a nonempty hard class K of actual errors sharing their first L bits.

For **each** choice of one compatible verifying ρ-row per word in K, let R be the rich words of K, using the survivor-restricted prefix masks of [R120a](../results/R/cycle120.md) on those rows. Rich means more than a prescribed unary number of distinct masks, charged in u. Then:

* Every cover of R by ρ-rows has binary affine dimension greater than a√bitlength(u) even after deleting ≤2g rows and ≤g residue columns. There is an identity of more than 2g genuine misses versus private covering rows.
* For any g arbitrary ρ-rows, more than g members of R remain uncovered. In fact

      Σ_{F in R} (1−2^(−δ_F−1))^g ≥ g+1,
      |R| ≥ (g+1) exp(g/2^(1+max_R δ_F)).

* Each word of K has J genuine old successes defeating active validation. Across the private words these partners are distinct. Their actual false clauses and clause-difference matrices satisfy G179b on the fixed bank. The strengthened learning conclusions of [PI-161](addresses186.md) may be required from the outset. None of the successes enter the count |R|.

Quantifiers over systems, bases and banks apply on the same B and protected scout. The prime is chosen within the indicated small-prime budget. The hard keys and K may depend on those choices. Failure to find any alternative in any allowed polynomial horizon, a late accepted trigger, or cross-key interference would refute the result.

## The common horizon and the physical gate

Take a fixed polynomial r in u and w=bitlength(b+2) sufficient for the active trips, including any additional bounded menus, with r≥k. Set

    D=45+9 ceil(log₂ k)+6(r+2),   H≥4D,   W≥2H,
    s=(J−1)²+1,   C=(k−1)s,   B₀=2DC,
    cutoff=max(L,H+2D(C+1)).

H,W here may be fixed polynomial functions of the initial data and w. Short means at most the cutoff. All tables have size polynomial in u+w including 36 rows per state, widths, marker and shifted halts. A sufficiently large fixed b=u^c dominates PB on these marked sizes. The degrees precede c. After [PI-118](unknown95.md) allow one further fixed polynomial for queries and prefix extensions, with no new table budget derived from the reply. Under no batch the provisional list contains every e error through b. Short entries are patched by [D94a](../results/D/cycle94.md) outside the final simulation. If no long entry remains, PB already forces the batch.

Use A181b, including the check for an old success lost just by scouting. On the protected branch no such loss occurs. At the first physical wall serve only an incoming live credit with matching static suffix and position residue. The first logical arrival at p=n−D+1 had to be enabled if the wall was still ahead. Every prior launch goal was smaller. [Z170c](../results/Z/cycle170.md)'s trie of all suffixes keeps the true outbound path through renewals. The H-step timer cannot expire on that leg. The aligned [R163a](../results/R/cycle163.md) first-arrival estimate plus D+B₀≤n therefore leaves at least 2r(n+1)+n+2 charged updates **on every passing positive**, even off list, or supplies a batch. Long listed entries pass. During the probe both work heads may write and move at full speed. Only actual payment moves suspend them.

Pre-wall emissions agree with every satisfying assignment or opposite units and labels supply a batch. An unused or excess position permits such a unit too. PI-159 therefore bounds listed preprinting by δ_F≤T. A prime separating at most kTh+T names has polynomial size in u+w by [Z115b](../results/Z/cycle115.md). Uniform bits on its residues hit each F with probability ≥2^(−δ_F−1) by PI-159. In particular there is a bank. One can construct a row per word directly by conditional expectation on A in the projection without alteration, since the expected number of unhit clauses is strictly below one.

## Dispatch without sacrificing another key

Use the permanent filters of G179a on signed residues, exact listed emitted strings, common passive observation and the L-prefix. Cap the maximum at T and test that it covers the prefix length. Separate different sets of ordered first-distinct signed residue descriptors of listed clauses by at most k² presence tests as in [R139a](../results/R/cycle139.md). Descriptor length is at most 2ρ. These filters suffice for equal truth on every ρ-row within each listed key. No exact test of an unbounded physical name is used. The prefix trie and the mask dictionaries disable only their own interventions elsewhere.

Give each key the fixed bank, padded if necessary, with the optional active tests of G179b and PI-161. Include all short growth descriptors of length ≤d and up to kJ previously selected descriptors. Require equality to the key on their presence. The vector for a literal says which bank rows make it true. Record only strict increases of the running union, ignoring redundant literals. This is determined by the ordered distinct signed residues. Thus every key member passes its own optional tests and every original bank member verifies the same words at that key as before. One trie of all growth paths and one monotone mask dictionary suffice jointly over every key. During complete clause crossings repeated literals do not increase the union a second time. Completed clauses arrive first in order. Along any listed path the dictionary has at most one change per descriptor. On an unlisted path with missing lookup turn off the affected active service. Combining tests only narrows the individual active triggers. The preexisting passive service has separate registers.

A local active option checks all its candidates, delivering a first valid one or resuming the suspended scout. It handles all listed words of that key. A key is hard if **every** such permitted option loses a prior e success through b. Choose one safe option on each other key. Since keys are fixed before these choices, their triggers are disjoint. This is a finite existential selection. Group the hard members by first L bits. If every such group has a sound simultaneous passive controller on the chosen polynomial budget, combine them by [D161b](../results/D/cycle161.md). The physical history to first arrival at L+1 depends only on this prefix, so initialize at its precomputed state there and continue on the pending scan. Across groups this costs a sum of state counts. Route hard keys to this controller, with [R171b](../results/R/cycle171.md) measured delivery on verified offers. Otherwise continue c. Route other keys to their safe active choices. After the outside short patch the resulting table solves every positive through b. A PB reply contradicts the no-batch guards. Hence some group K defeats all these passive tests.

## Counting actual errors

Apply the two dictionaries of PI-156 to K on residue columns. The poor words cost at most 1+k times the mask threshold in the sparse prefix dictionary and 1+k² survivor states. For a rich-word cover thin to at most k rows. A dimension violation after row and column deletions costs factors at most 2^(2g), 1+3^g, and 1+4(z+1)·2^floor((z+1)²/4) for residual dimension z≤a√bitlength(u) by [G165a](../results/G/cycle165.md). All factors and their joint product are polynomial, including the parser and prefix checks. A missing lookup abstains. On an observed positive, all residue hits are evaluated on actual names. Hence even a collision is harmless for a row that passed this test. This gives the prohibited controller. An irredundant subcover by the chosen rows gives a different private word per row and a square identity. Private words cannot share a permanent key.

If g rows left at most g rich words uncovered, add one row per remaining word and delete all ≤2g rows. Thus every random sample of g independent uniform rows leaves at least g+1 words. Taking expectations and applying the individual hit bounds gives the stated sum. Bounding each summand above by exp(−g/2^(1+max δ)) proves the count. For any fixed bound d₀ on δ, take a large enough fixed a that the count exceeds k≤u. Therefore bounded projected codimension suffices for a batch **on the protected branch**, even with arbitrary numbers of names under the stated polynomial rank budget. A large parameter T does not imply bounded δ. See [D189](../results/D/cycle189.md) for the stronger multi-flat estimate with an enlarged prior controller budget.

For each hard key the failed active options are now affordable. Each loss has to falsify the designated row. Its new growth descriptor is absent from its anchor. Require all later triggers to agree with their own anchors on every earlier descriptor. This gives unit diagonal and zeros below in the G179b difference matrix. Each false descriptor has more than d growths and their newly covered rows witness a triangular literal matrix. Disjoint keys and the adaptive tests give J distinct losses per selected key. By [G173b](../results/G/cycle173.md) private names alone could never justify this conclusion about clauses.

The proof also works on the supplied common-period and bounded-emission premise of X182b without affine data, replacing the probability by the actual fraction of ρ-rows solving each word. There is no asserted efficient method to choose a hard class from PB. An FP selector suffices for explicit guarded tests given the choices. See [Z184](../results/Z/cycle184.md) for a separately verified certificate search.
