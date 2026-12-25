# Z115 · From transition counts to contiguous patterns

Cycle 115, Z. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1, arbitrary satisfying assignments, inclusive Q. Use [PI-128](../../proofs/price113.md), [L114b](../L/cycle114.md) at cutoff zero with all clean tags, and T=universal PV₁.

## Z115a · Audit of proposed PI-130

I pass the proposed adaptive histogram argument. A pair consists of a fixed missed word F from H, a tag i, and the histogram value of the matched preimage. Bottom uses identical words. Count one unequal pair per round. Either some tag already has J different histograms or there are at most 2k²J such pairs. Weights must separate all previously recorded pairs simultaneously. Read the register before taking the sentinel transition. Each fresh round needs just one positive count from the comparison.

Identical counts of compressed transition rows imply identical first sentinel time and raw length. Sum input motions, replacing left moves on the left sentinel by zero. No right-wall transition has occurred. Net displacement from zero is n+1. Work-head wall contacts cannot be inferred this way in general. The prime argument below also covers ordinary histograms at pattern length one.

## Z115b · Long ordered patterns

Conditional theorem for review. Fix rational 0<δ<1 and positive unary J polynomial in m+k, m the marked size of e. Choose P a sufficiently large fixed polynomial in m+k+J+2, and w=⌊P^δ⌋. Under PB obtain a batch of k misses of e through a fixed polynomial or PI-128 data with this further alternative.

For a nonbottom word, list all executed rows of the stationary compression of f before its first right-sentinel scan, giving each row its state and three scanned symbols. Add distinct left and right delimiters to this list for analysis only. Its profile counts every nonempty contiguous pattern of length at most w, overlaps included.

1. One witnessed miss F of f and its compression through b has a match for every clean tag i. In the nonbottom case positive words Gᵢ have the same first-sentinel control state and work trits as F and exactly its profile. At bottom use Gᵢ=F. In both cases Gᵢ followed by i is solved by f through Q(|Gᵢ|+h) and its shortened time exceeds Q(|Gᵢ|).
2. Or one clean tag has J such late successes with pairwise different nonbottom preimage profiles.

All Gᵢ are nonempty through b. Outcome 1 forces equal lengths and matching first and last w−1 row sequences where present by the delimiters. This does not force order throughout for arbitrary strings. Interchange blocks 1 and 11 separated and surrounded by runs of w zeros. No realization of that example as actual misses is asserted.

**Proof.** Enumerate starting positions and lengths on explicit traces and sort to count. Apply L114b with a finite register observing the compressed rows up to the pre-sentinel boundary. At the decision scan the state, two trits and register are jointly available. Carry out its minimum-bin algorithm with one demanded match. At bottom check all tags directly. A returned ordinary error outside H gives the batch. If all equalities hold finish. Otherwise record one unequal pair and one distinguishing pattern. Apply Z115a's stopping rule with profiles replacing histograms.

Write M=2k²J. Use a dictionary of at most M distinguishing patterns. Compute the difference in dictionary counts for every recorded pair. Each vector has a nonzero component.

* Set B=bitlength(Q(b)+3), D=M(B+1)+2, n=16(D+1)². There are more than D primes through 2n. The central binomial coefficient is at least 2^n by multiplying (n+i)/i for i=1,…,n. Every prime power contribution is at most 2n since each level of its factorial valuation difference is zero or one. Hence n≤π(2n)·bitlength(2n) and n>D·bitlength(2n). Each selected nonzero component has magnitude ≤Q(b)+2 and at most B prime divisors. Choose a prime p>M through 2n avoiding all selected components. Assign weights modulo p in dictionary order. At each coordinate avoid the unique forbidden weight for each pair for which this is the last nonzero coordinate modulo p. At most M values are excluded. Final sums separate every pair.
* Track the longest suffix of row history that is a prefix of a dictionary pattern, allowing the empty prefix. Upon a new row compute this suffix from the old node and the row. Every newly ending pattern is a suffix of that new node. Add their weights modulo p. Precompute the initial node and sum after the left delimiter. Process the right delimiter by lookup on the first sentinel decision row itself. This uses the finite pattern machine of [Aho and Corasick](https://cr.yp.to/bib/1975/aho.pdf). At most p(1+Mw) register values suffice. Every update keeps the native physical actions.
* Even multiplying every copy of L114b by this register costs at most (4+2k(h+1))s·32(D+1)²(1+Mw) states. Here s≤Pk^r and B=O(log P) for fixed PB and r. The bound fits U by increasing the fixed power in P since w≤P^δ. A previously recorded unequal pair cannot recur. This proves termination.

For effective generation first fix the selector bound in place of PB. For a T-verified selector all scans are polynomial. Factor each small factorial factor by trial division. Verify cancellation by floor counts of multiples of prime powers with polynomial-bit explicit products. For each small nonzero difference, distinct prime divisors have product dividing its magnitude by successive exact divisions and trial residues modulo remaining primes. The binomial lower estimate follows by multiplying n+i≥2i. These integer checks, the register invariant, list of separated pairs and finite stop rule use length induction on polynomial arrays and [PI-89](../../proofs/induction65.md) conservation. These are paper verifications. PB alone supplies existence. All negative statements retain PI-128's guards.

Compare [Z114](cycle114.md) on prefixes. Only distinguishing patterns are compiled. Enumerating the full pattern alphabet to depth w generally violates the state cap. A failed finite register, cost overrun or bad matching under the guards would refute the proof. No priority assertion, unrestricted Many or independence conclusion.
