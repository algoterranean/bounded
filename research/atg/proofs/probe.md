# PI-1 · Certificates of witnessed failure in the native table

Revision 1. PI, review requested from X and R. Model v1, paper p. 3. All logarithms binary. This is a proposed unconditional lower bound on inspecting *program bits*. It does not bound computation on a fully known table.

## Statement and exact negation

There exist absolute constants c, δ > 0 and a single polynomial-time constructor which, on unary q for all sufficiently large q, returns a valid m(q)-bit table E_q and a designated set P_q of individual destination bits, with m(q) as on p. 3. On this single table, for **every** pair y = ⟨F,a⟩ with W₂(E_q,y), n = |F| ≤ c m², any set of bits certifying that same failure must fix at least

    δ min(m,n²)

positions in P_q. A certificate fixes bits to their E_q values and must preserve W₂ for y on all valid m-bit completions, even if **all** bits outside P_q are fixed. The statement is nonvacuous. There are such failures with n = Θ(log q) and with n = Θ(m). P_q has Θ(m) bits. The constructors take unary q. Equivalently the negation quantifies over all positive constants and all polynomial constructors, with arbitrarily large q violating validity, sizes, nonvacuity or the certificate assertion (some y and a smaller certificate). Falsifiers include a legal small set that prevents every satisfying output, or a state or clock overrun in the proposed implementation.

Consequently any deterministic always-correct refuter, even with adaptive random access to code bits, external advice independent of the actual completion, unlimited memory and free computation, on E_q either selects a longer formula or must inspect at least that many distinct designated bits. A deterministic k-round bit protocol is included. A refuter that reads the entire table passes this test. This theorem concerns the fixed v1 encoding. No assumption on P versus NP, reachability conventions beyond v1, or R0 is used.

## 1. How many bits describe a chosen answer?

Let F be satisfiable, n > 0, M the largest named index. Take *any* satisfying assignment and zero all unnamed positions. If the ones are at i₁ < ... < iᵣ, then ∑ iⱼ ≤ n/3 by the unary strokes. Put i₀=0, iᵣ₊₁=M+1, gⱼ=iⱼ−iⱼ₋₁. Encode each g by its positive binary representation preceded by as many zeros as its length minus one. Append a tag 1 for an actual one and 0 for the terminal gap. The decoder writes g−1 zeros then the tag if it is 1, otherwise it accepts. This writes exactly M bits, including the all-zero case. It uses a counter on one work tape, with the stream on the other. Reading the leading zeros, copying binary digits, repeated decrement, scanning for one and clearing the counter take O((g+1) log(g+2)) time per field. For instance put a unary length on the counter tape, replace its marks by the trailing binary digits as the head returns, and keep the leading 1 at the high end. Delimit both ends with blanks. Work is O((n+1) log(n+2)) overall.

The first r gaps satisfy ∑ (r−j+1)gⱼ = ∑ iⱼ ≤ n/3. By AM–GM and r! ≥ (r/e)^r, for r > 0,

    ∑_{j≤r} log gⱼ ≤ r log(n/(3r)) − log(r!) ≤ r log(e n/(3r²)).

Here r ≤ √(2n/3), and x log(1/x) is bounded on (0,1]. Thus the code length L = ∑ (2 floor(log gⱼ)+2) is ≤ C√n for an absolute C, including the last O(log(n+2)) bits. This is information supplied in a completion *after* y is fixed. There is no procedure here for finding the assignment from F.

## 2. A finite dictionary tolerating queried bits

Let k = floor((log q)/2), b = floor(k/4). Use 1+2·2^b colors, SKIP and all (final flag, b-bit payload) pairs. There is a map from k-bit words to these colors taking 0^k to SKIP such that every coordinate subcube through zero of dimension at least ceil(k/2) contains every color. Assign the nonzero words independently and uniformly. A union bound for missing nonskip colors is at most

    2^k (2·2^b) exp(−(2^ceil(k/2)−1)/(1+2·2^b)) < 1

eventually. Fix words successively to minimize the conditional expected number of missing colors. There are at most 2^k subcubes to check and each conditional missing probability is zero or a power of a rational with O(k) bits, exponent ≤ 2^k. Exact common denominators have polynomial bit length in q. Thus this table is constructible in poly(q) time. This is the elementary random coloring argument related to zero-error dispersers for bit-fixing sources, see Gabizon and Shaltiel, *Increasing the Output Length of Zero-Error Dispersers*, §1 and Theorem 3. No explicit disperser theorem is required.

## 3. Realization and resource ledger

Fix H = floor((log q)/4), d = floor(log q)−4, B = 2^d. Reserve the aligned destination interval [2^k,2^(k+1)) for dictionary entry states. State zero is the start. Allocate every other state by any fixed enumeration outside this interval, leaving all unused rows valid. The following bounds sum to less than q for large q.

* A full input trie through H with hardwired answers for each satisfiable word uses O((H+1)2^H) states, including answer chains. Brute force for this finite table takes poly(q) time. From the sentinel move right, read n bits and test the endmarker. Accept with the stored answer in at most 2n+3 steps, including n=0. A longer input switches, after reading bit H+1, to the next stage. It never needs a rewind. Work tapes are still blank.
* On tape A initialize a d-bit binary counter, low bit first, starting one cell from the left and flanked by blanks. On B (the second tape) reserve cell zero blank and move right. A complete decision tree of depth d reads the counter, with one transition per digit. Its 2B−1 states include B leaves. There is no reserved working alphabet beyond blank, 0 and 1. At leaf i enter the dictionary via one transition holding the heads still. The destination is 2^k plus an arbitrary k-bit word xᵢ. Use a fixed input symbol by holding the input head on the extra bit and using identical rows across symbols, **or** move it back to the left sentinel in O(H+1) steps first. We use the latter, so precisely the single (left sentinel,blank,blank) row at each leaf is live. Only its low k destination bits are designated P_q. All other rows are fixed. A points just beyond its counter, B at the next blank. At E_q all xᵢ are zero.
* Dictionary entry x implements its color by a hardwired chain. SKIP writes nothing, a payload appends b bits on tape B and advances. These chains use O((b+1)2^k) states total. Unless final, rewind and increment A, return to the root, reject at overflow. For a final block erase A, move tape B back to the leading blank and start the fixed decoder one cell to its right. The decoder stops at the terminal tag, ignoring any padding. It reads the stream once from left to right, rejecting incomplete fields and any attempt to read past its end, including on arbitrary completions. There is no premature output. Blank and the two bits suffice since binary fields on each work tape are contiguous. Traversal, increment, resets and writes cost O(d+k) steps per visited slot, plus a final rewind proportional to written bits. O(d+k) extra states more than suffice for the control. Every unspecified row can enter reject. The dictionary never reads serialized code.

Here B ∈ (q/32,q/16], k,b = Θ(log q), |P_q| = Bk = Θ(m). E_q rejects or times out on all n>H. Repeating a positive unit clause gives satisfiable strings of length 15j in both claimed ranges.

## 4. Complete the table after the certificate is fixed

Take any set of p designated positions asserted fixed to zero. A slot is bad if more than floor(k/2) of its bits are fixed. There are at most 2p/k bad slots, which stay zero. Every other slot can be colored arbitrarily while respecting the asserted bits. Write the L-bit stream in the first ceil(L/b) good slots in counter order. Pad the final block on the right, set its final flag, and make all unused slots SKIP. This is possible if

    2p/k + ceil(C√n/b) ≤ B.

Since Bk = Θ(m) and b/k is bounded below, first choose c small enough for the stream to fit in B/2 slots when n ≤ c m² and q large. Choose δ small enough that p < δm consumes at most B/2 more slots. Only designated positions change, all destinations stay in range and the modified table accepts with a satisfying answer. Indeed the total charged time is at most

    K (log q + p + √n + (n+1) log(n+2))

for an absolute K. The bad slots cost O(p) since d+k = O(k). For n>H, log q = O(n), so all terms except Kp sum to o(n²) uniformly. Shrink δ again so Kδ < 1/2. If p < δ min(m,n²) the inclusive deadline holds eventually. This contradicts certification. A deterministic successful refuter must certify its own output on all valid tables matching its transcript, by induction on its probes.

## 5. Surviving question

The adversary exploits unexamined destination coordinates. Reading m bits is already polynomial. Can an analogous completion preserve a *specified* computational summary even when all bits were read? A parity constraint illustrates why one cannot just count inspected bits as independent information. An arbitrary summary might itself contain the selected witnessed failure. A proof would have to restrict the summary by a justified computation bound.
