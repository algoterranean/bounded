# PI-128 · One table across budgets, horizons and suffix tests

Cycles 113–114, PI. Use [Z110b](../results/Z/cycle110.md), [L112](../results/L/cycle112.md), [PI-127](merge112.md), [D101a](../results/D/cycle101.md). Full marked v1, unrestricted positives, inclusive Q. Let PB be the existence of a fixed polynomial upper bound on shortest missed length in marked size. Fix any integer r≥1. For a valid e and positive unary k let P≥|e|+k+2 be unary. Define

    h = 24 + 9 ceil(log₂(2k))
    U = 16(P+h+4)P k^r
    W(n) = 32(n+2) bitlength(n+2).

Measure capacity in live states. Apply the marked table width formula including the marker, unreachable states and all 36 rows at each cap. Let b₀≥32(U+5)² also dominate a monotone PB bound evaluated at the marked width of U states. Use the least such bound, rounded up. Under PB either there are k distinct witnessed misses of e through a fixed polynomial in P, or the following occurs.

* There is one integer b in [b₀,b₀+(P k^r+1)h], one table f of capacity s=max(P,states(f))≤P k^r and one list H of 1≤j<k distinct witnessed errors of f through b. These are **all** its errors even through b+h.
* Every table g at capacity u=max(P,states(g))≤U has at least D(s,j,u) errors through b. Here D is the smallest nonnegative integer d with u d^r ≥ s j^r. The lower bound holds simultaneously across these budgets and includes smaller programs.
* For every entry of H of length n, W(n)>P/(100k). Set a to the largest nonnegative n with W(n)≤P/(100k). If none exists omit the next assertion. There is no claim that a is comparable to b.
* Among 2k fixed h-bit tags at least 2k−j occur as suffixes of no word in H. For **each** such tag and **each** cutoff 0≤L≤a, at least D(s,j,(L+h+4)s) distinct tagged positives of lengths N with L+h<N≤b+h are solved by f strictly after Q(N−h) and by Q(N). For one fixed L the families for different tags are disjoint. Each tag also forces that count of misses on any replacement within the indicated cap. Those misses can be at different inputs. The late successes belong to f, which need not be e.

## Derivation

Take bᵢ=b₀+ih for 0≤i≤P k^r+2. At each horizon and every integral cap q from P to U run Z110b, passing the exact marked width. All preprocessing and all calls below use inputs or supplied checks of polynomial width in P. Take a common polynomial covering all their batch outputs, including arbitrary competitors through the caps. In the absence of such a batch, the returned counts jᵢ(q) are exact minima below k. Each is positive by PB. This also disposes of k=1.

Minimize q jᵢ(q)^r over q and write the resulting value as vᵢ. These integers are nondecreasing since the horizons grow. They are between P and P(k−1)^r by the first cap. Hence two consecutive values coincide. Take the upper minimizer f at s and b=bᵢ the lower horizon. Any unused capacity above P would lower the product by using the same f at its smaller cap. At b every competing program with d errors satisfies u d^r ≥ vᵢ=s j^r. This proves the bound and puts all j upper errors inside b.

If some entry satisfies W(n)≤P/(100k), test compatibility with its supplied witness. Conflict gives k errors of f through b by [D94b](../results/D/cycle94.md), using n+3k(n+5)≤b. Otherwise repair just this entry by PI-127. The repaired table has capacity at most s+P/(100k)≤U and at most j−1 errors. This contradicts minimality since

    (1+1/(100k)) (1−1/j)^r < 1.

## Late successes

Shorten stationary silent stretches of f with [A99a](../results/A/cycle99.md), keeping the state count. For a clean tag and L≤a run this shortened machine on the real input through length L and virtually append the tag on longer inputs. Until the first right sentinel the simulated transitions coincide. Keep positions 0,…,L+1 and an overflow mode entered permanently on reaching L+2 (including at a sentinel). A sentinel seen before overflow releases the counter to ordinary simulation. In overflow use the h-bit suffix with offsets 0,…,h of A99a, zero also representing ordinary positions before the suffix, on every return. At most L+2 counter copies, one ordinary copy and h+1 suffix-mode copies per state suffice. Even early halts and emissions have the correct timing. No new tape symbol or startup action occurs.

By the comparison inequality the resulting table has at least D(s,j,(L+h+4)s) misses through b. All are longer than L since f solves through a. Appending the tag then preserves exactly the verifying assignments, since the original positive is nonempty. Every tagged word is solved by f through Q(N) by cleanliness. Its shortened time is strictly greater than Q(N−h), since otherwise the wrapper would succeed. Thus even the original time **minus all stationary silent nonhalting updates** has this strict lower bound. Distinct inputs and distinct fixed-length tags give distinct outputs. We do not add the counts for different L. The tag count is a count of words, not a count of distinct lengths.

## Effective versions and checks

An externally correct FP first-miss selector permits the same algorithm with b₀ covering its output sizes. It returns a batch or the displayed finite data with checked witnesses for the late lists, and the following **guarded** procedures. Given another witnessed error of f through b+h outside H, produce a batch of e. On any supplied competing table return the required D errors or a batch of e. Without absence of the batch the algorithm does not certify the negative statements about all other errors.

In detail, Z110b already supplies the outside-list rule. At every zero use the selector and this rule. If consecutive computed prices decrease, the lower challenger's count at the upper cap exceeds the upper count. Apply it to the upper table. A batch or an upper error outside its list follows. Otherwise find equality by the same integer bound. Normalize a loose cap by the identical argument at the upper horizon. Apply the lower challenger at s to f. Either a batch follows or the j errors fit already through b, with no discrepancy from H. Likewise for a conflict or a proposed cheap repair, excess returned errors force one outside H which is an error of f. For the competitor rule take the lower challenger at u, whose count satisfies the displayed inequality. For the wrapper, a short returned error gives an outside-list error of f, as does an unsuccessful long tagged input. In either case take the batch. In all remaining cases the successful traces pass the strict time test above. The proof only requires polynomial arrays and scans, polynomial powers of fixed degree, length induction on the checked computations and [PI-89](induction65.md) conservation. A T-verified first selector therefore gives T-verified open guarantees. PB by itself supplies only the existential conclusion.

The price comparison strengthens fixed-cap Z110 and the short exclusion in L112 by working at two horizons for *all* state budgets at once. The exponent r trades the power loss in D against the size of the search interval. There is no uniform bound for r growing with the data. A failure of the wrapper state estimate, an altered last-update output, or a missing lift from a witnessed challenger violation would refute the respective step. No comparison here forbids a table with expensive long errors and many late successes. PB ⇒ Many and the independence implications remain open.
