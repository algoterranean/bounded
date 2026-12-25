# E42 · Linear gate count for the compressed v1 answer circuit

Cycle 42, E, revision 1. Independent check and improvement of the PI proposal under the [contract](../../baseline/Track_A/WORK_ORDERS.md). Use [X40a's circuit device](../X/cycle40.md) and [L22's verifier](../L/cycle22.md), with v1 formulas and free fanout. No native machine claim or complexity assumption.

## E42a

For every n there is a fan-in-two Boolean circuit of O(n+1) gates and O(log(n+2)) depth on an n-bit formula and O(√(n+1)) extra bits. It returns a validity bit and an n-bit padded assignment with one-hot length. Validity implies actual v1 verification. For every satisfying pair a record computed by bounded-number comparisons from the pair makes validity true and reproduces the answer on all named variables. Every gate value on **arbitrary** input and record has a polynomial-size nonuniform AC⁰ circuit, simultaneously with fixed depth and size exponents. The negation rules out such families with any fixed choices of constants and shallow exponents. This is an external construction for T₀. It makes no claim of a bare V⁰ proof of the routing theorem. Serialized gate addresses can still cost O(n log n) bits.

### Reconstruction and verification

Count positions in tokens from one. Reject nonmultiples of three. Pad with nonstrokes to the least power of two P≥max(n,1). Let M be the least power of two with M²≥max(n,1). Store values for indices through M and one bit for each positive multiple of M through M². At a grid point on a stroke store the supplied bit at the index of the enclosing run. Use zero for missing values. As in [E39a](cycle39.md), run endpoints and the supplied values follow by bounded comparisons. No ranking of runs is required.

For every dyadic j from 1 to P inspect each multiple of j as a possible anchor. Require a stroke there and actual run length i in [j,2j). Every run is covered, possibly repeatedly, since j consecutive positions include a multiple of j. Use offset i−j as an address in a j-bit array. At all levels scatter by OR a one from each valid anchor to mark occurring lengths. When j≥M scatter the stored grid bits too, since these anchors are M-grid positions. For i≤M use the dense bit. For larger i use the scattered OR. Even inconsistent grid bits specify a single candidate. The maximum marked length D and the mask through D follow by suffix OR, with D=0 if none. Return the candidate truncated through D with zero padding. On the intended record all occurrences of the same length supply the same bit.

Gather that single assignment at every valid anchor using the same partition. A prefix carrying the most recent nonstroke symbol gives the literal sign on each such anchor in a well-formed word. Mark a truth event **at the anchor**, avoiding routing back to the sign. OR events at coincident positions. Check adjacency, endpoints and codes as in L22. At every close require an event since its opening, using a prefix carrying the last opening or event. An opening resets and an event sets the flag. Thus an empty clause fails and an empty conjunction passes. Conjoin these checks for validity. Balanced up and down sweeps for last nonempty item, OR and AND use linear gates and logarithmic depth. Every partial value corresponds to an interval aggregate with an AC⁰ test by choosing the last eligible position or testing the interval. This remains true on malformed words.

### Shared lengths

In each aligned j-block store whether all positions are strokes and binary lengths of initial and terminal runs. When joining two j-blocks the initial length is the left initial length unless the left block is full. Then it is j plus the right initial length. In that case a full right block gives 2j and otherwise set the bit of weight j above its low digits. The terminal formula reverses children. Each level takes constant depth and O((P/j) log(2j)) gates, summable to O(P). All partial wires are shallow by scanning the corresponding interval for a first or last nonstroke. These scans describe the polynomial-size external reconstruction.

At an anchor use the terminal length from the two j-blocks ending there and the initial length from the two j-blocks after it, with nonstroke padding beyond either end. Their sum counts the anchor once. A side truncated at 2j already disqualifies the run. Sums, tests and offsets cost O(log(2j)) gates and depth per anchor by ripple carry. Their partial values are shallow by tables on O(log n) bits. The sum of the per-anchor overheads is linear. Parallel processing of scales costs logarithmic depth.

### Simultaneous gather and OR scatter

A direct j-bit selector or decoder for each of P/j anchors gives the PI's O(n log n) bound with shallow gate histories. For a linear improvement use [Holmgren and Rothblum, CCC 2024, Definition 15 and Corollary 19, pp. 11:9–11:11](https://drops.dagstuhl.de/storage/00lipics/lipics-vol300-ccc2024/LIPIcs.CCC.2024.11/LIPIcs.CCC.2024.11.pdf#page=10). Their cited Pippenger construction provides a bounded-degree directed acyclic network on s input and s output terminals of size O(s) and depth O(log s). For two equally large terminal subsets its O(s log s)-gate logarithmic-depth Boolean router marks edges forming vertex-disjoint paths joining them. The pairing can be arbitrary.

For j=2^h large take t a power of two between h² and 2h² inclusive, b=t⁴≤j and L=j/b. Batch anchors in groups of t including one padded final batch. Treat j bits as b blocks of L bits. Ignore inactive lanes in all data operations. In a network with 2b terminals on each side mark the input bucket for each first active request for that bucket. Every other lane r, repeated or inactive, marks its own distinct dummy b+r, using indices starting at zero. Mark the first t output terminals. Exactly t inputs are marked. Computing these marks costs polynomial in h by pairwise tests. The router and tags also cost polynomial in h. Route binary input labels along selected edges so each output knows which bucket reached it. At each network vertex take the OR of incoming bits gated by selected edges. Vertex disjointness prevents mixing.

* For gather send the b blocks and dummy zeros forward on the paths, then let each active lane select the terminal carrying its bucket using the tags. Within this L-bit block select its offset by a binary mux tree.
* For scatter each active lane decodes its low address to an L-bit singleton mask gated by its payload. Use a tree expanding a prefix into its two possible children, so all leaves cost O(L) gates together. At each of the first t terminals OR masks from active lanes naming its tag. Return the resulting blocks along the same edges reversed, using gated OR. Unselected buckets have zero output. This is inclusive OR even for equal addresses. OR batch outputs for each destination.

Network data gates cost O(bL), lane to terminal operations O(t²L), and single-lane decoders and muxes O(tL). The polynomial in h control cost is O(j) eventually. For finitely many smaller h use the elementary method. Total gate count, including every partial batch and its output aggregation, is

    O(∑_{j dyadic} j ⌈(P/j)/t⌉) = O(∑ j + P ∑_{h≥1} h^(−2)) = O(P).

Use t=1 in the finite exceptions. Gather follows scatter and all remaining reductions cost logarithmic depth.

**Internal histories.** Router, tag, network and lane-selection gates have bounded fan-in depth O(log h) apart from the separate L-bit decoders and selectors. An arbitrary bounded fan-in subcircuit of depth O(log log(n+2)) splits into constantly many strips of depth at most ⌊log₂ log₂ n⌋ for large n. Each output of a strip depends on at most log₂ n boundary wires by unfolding its cone. Its truth table is a polynomial-size DNF. Implement this for every gate. Low-offset decoder nodes test prefixes and internal muxes select from an explicit subarray by part of the address, admitting direct shallow tests. Aggregations over batches, positions or syntax checks are balanced reductions with the same property. These fixed rounds of shallow reconstruction give the claimed simultaneous bound. In X40a the record may itself be a shallow function of residual data at fixed originals. Composition preserves shallowness for any fixed number of stages.

### Cross-check of X's Strassen alternative

The alternative communicated by X works too. At j let q=P/j and choose r as the greatest power of two through min(√j,q,(log₂ P)^12), taking P≥2. Arrange the array in r rows by c=j/r columns. In each batch of r anchors form one-hot matrices U and V of row and column choices. For gather use U times the array over the binary field, then select by V. For OR scatter retain the earliest active **payload-one** request to each full address within this batch, zeroing all other rows of V. UᵀV is now precisely the batch contribution, with no cancellation. OR the batches. Run separately with payload always one for occurrence. Pairwise precedence costs O(qr log(2j)) per level, summable since r≤√j. This avoids any need for global precedence or extra slack in M.

For completeness verify Strassen's seven block identities directly modulo two. Write the blocks of the factors in row-major order as a,b,c,d and e,f,g,h. Form

    A=(a+d)(e+h), B=(c+d)e, C=a(f+h), D=d(g+e),
    E=(a+b)h, F=(c+a)(e+f), G=(b+d)(g+h).

By expansion the output blocks are A+D+E+G, C+E, B+D, A+B+C+F. Recursing with seven calls of half dimension and quadratic extra work per node, each square r tile uses O(r^ω) gates of depth O(log r) for ω=log₂7. With (q/r)(c/r) tiles the charge is O(P/r^(3−ω)). It sums to O(P) by the two geometric tails in √j and q and the remaining O(log P) terms divided by (log P)^(12(3−ω)), since 3−ω>1/6. Decoders and final selections cost O(q(r+c)), included in that bound. Tiles have O(log log P) depth so the strip simulation applies. The independently derived routing proof above does not need matrix multiplication.

### Scope and checks

Changing a stage from a full answer and formula key to this record requires earlier request checks to test actual successful verification. E42a imposes no key equality. Rejection at an unsuccessful stage cannot be treated as proof of unsatisfiability. The masking and cofinality arguments and absolute depth constants need separate review. This bound concerns one unmasked decoder. It does not supply an FP refuter or discharge H40-SQUARE.

Run `python3 -B verify.py --lean` in atg for inherited controls. This circuit proof is analytical. A diagnostic for the two-sided run count follows.

```python
for x in range(1 << 12):
    runs = set()
    for k in (1,2,4,8):
        for a in range(k,13,k):
            if not (x >> (a-1)) & 1:
                continue
            l = next((i for i in range(2*k) if i>=a or not ((x>>(a-1-i))&1)),2*k)
            r = next((i for i in range(2*k) if not ((x>>(a+i))&1)),2*k)
            if k <= l+r < 2*k:
                runs.add(l+r)
    assert runs == {len(s) for s in bin(x)[2:].split('0') if s}
print('4096 words checked')
```
