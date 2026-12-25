# R19 · Validation of several native candidates

R, model v1. Implementation audit only. [PI-14](../../proofs/locality.md), [PI-16](../../proofs/criticality.md), [PI-17](../../proofs/selector.md) and [R15](cycle15.md) give the individual banks. Here a proposal is a tentative word supplied by one such bank, not an extra input. At no point does a program receive an external assignment or selector output. No correctness of any individual candidate circuit is used in the machine argument.

## Guarantee

For sufficiently large q one table can inspect K such proposals at the given formula length and return a verified assignment whenever any of them provides one. This holds on every setting of the data, including malformed early streams. Take w=floor(log₂ q), h=floor(w/4), H=w^B and K≤c₀w for sufficiently small c₀>0. On short words, use the blocked form below when K is order w. K=floor(√w) also works with individual bits. For sufficiently large constants B,C, the long routine applies on H<n≤N=floor(c m²/w^C), leaving room to enter R12a on n>N if desired. A counterexample would require a bank configuration with an available correct proposal lost to time, premature output, invalid data in a different bank, or an overrun of the q-state budget. This claim does not by itself prove an output lower bound for a list of circuits.

## Short branch

Use the original direct trie for n≤h, including the empty input and its four-step deadline. Only after reading bit h+1 can the multiple-candidate controller start. Scan at most to H+1 with a state counter. On the short branch require well-formed syntax. Make a mark in cells 1 through M of work tape A, where M is the maximum index. Starting at a special fixed origin symbol at cell 0, walk one cell right per unary stroke, marking the visited positions, and return to the origin after the name. Use one work symbol for the origin, one for marks and the blank for the end. This is O(n). There is no initialization sweep of H positions at n close to h.

For each candidate use an independent bank. On a visit, read each next proposed bit by its permutation chain, writing to work tape B at cells 1 through M. No transition appends external output. Consume a mark on A by moving right, without erasing it. When A reaches the first blank the trial ends. The destination of each chain is known by the bank and its position. A decision state checks the next mark and enters the next chain or validation. Return A to its origin, and B from its first trailing blank to its blank cell 0. A zero-length case can be handled separately.

On B both 0 and 1 are nonblank. Rescan the formula. Walk out on B along each unary name and return to the leading blank. Keep the clause truth bit in the control. The walk for a literal of index i costs O(i+1), so all clauses take O(n). On verified success copy cells 1 through M to the native output and accept. On failure erase B and restore all heads, retaining the marks on A. A cleanup sweep can either follow those marks or use a fixed left marker during erasure. Even if verification rejects early, first return B to cell zero from the current visited prefix. No third tape, uncounted copy or read of the external output is used.

With t=floor(log* W) layers, individual bits cost O(n+Mt) per candidate. For K=⌊√w⌋ the ratio to n² is O(K(1+t)/w)=o(1). For K up to c₀w group b=ceil(log₂ w) bits in one terminal word. The endpoint leads to a b-state path that writes the proposal bits to B while consuming marks. Check for exhaustion **within** the block so a partial final block never overruns M. The cost of all blocks on one trial is O(n+ceil(M/b)(t+b))=O(n) since b=o(n) and t≤b eventually. Thus for sufficiently small fixed c₀ the total remains within the inclusive clock using w<4n. Choosing W a power of two of order q/w^(2B+5), all chain and path states together are O(K ceil(H/b)(t+b)W)=o(q). The bit variant has the same slack. A simple way to retain the candidate index through a return is to duplicate the verifier and local control once per bank.

For expected sensitivity of grouped labels, fix a nonzero b-bit mask u. Represent the word at each address j as a uniform independent base word xor Zⱼu with additional independent fair bits Zⱼ. Conditional on the bases, single-bit sensitivity in Z tests a change by u. The unconditional words are uniform. Apply the [R15](cycle15.md) sensitivity argument to both original and hybrid prefixes and sum over fewer than 2^b masks. The factor is O(w). This statement concerns the sensitivity estimate only.

## Long branch and arbitrary bad streams

Only after the H+1 test count n to a saturated N+1. For H<n≤N determine M, n and the stream parameters in O(nw+poly(w)) using binary counters. Recomputing them for each bank is permitted. For n>N restore the input and both work tapes before the optional replay boot. That branch has emitted nothing.

At each bank use tape A for local arithmetic and addresses and B for the accumulated raw gap stream. To preserve PI-14's lookup discipline, leave the input at the left sentinel, the address head at its trailing blank and the receiving head at a blank at a leaf. Use one fixed address-tree exit for the bank. A next-word phase can be kept on an adjacent scratch track, or in a constant number of copies with consistent data. Index, bit and group loops are represented on tape, not as distinct return addresses. After transposition, clear arithmetic scratch, retain counters on A and rewind B. The final stream is contiguous with blank separators. The arithmetic work does not depend on the data values.

During expansion store a tentative assignment prefix at the left of A and O(w)-bit counters immediately to its right, including the count remaining to M. Shift the counter region one cell when appending to the tentative prefix. Reading the next raw field on B thus needs no long shuttle. Use the following precise rules.

* Reject the trial at a missing bit of a required field, too many leading zeros for a positive integer through n+1, or decoded gap g>n+1. There is no loop of length 2^stream-length.
* Consume at most the remaining count to M, using g−1 zeros and the optional one indicated by the tag. Reaching M succeeds in producing the tentative word even inside a zero stretch. A terminal tag before M abandons the trial. Ignore unused trailing padding after M.
* Do **not** reject merely because g>M+1. The intended common word may extend past the actual maximum after a change of formula. All its gaps are at most n+1. Rejecting at M+1 instead can discard a correct truncation.
* Verify the tentative word against the actual F before output, by the same unary walks as above. Erase the stream and all scratch on failure, using a marked occupied span if needed. Rewind the input. Only a verified word can reach the native output.

Each successful or interrupted field consumes a bounded number of O(w)-bit counter passes in addition to O(w) per appended bit. There are at most M+1 such fields before success or abort since each nonterminal contributes at least one bit unless truncated. Thus expansion and cleanup cost O(nw+poly(w)) even for adversarial data. Bookkeeping tags on tapes can use fixed physical blocks, with the lookup's designated blanks kept physically blank. The implicit constants are independent of K.

## Uniform long ledger

Write U=O(w^(A+b₀)) for the PI-16 restriction multiplier. Use output dimension p₀ℓ=Θ(√n), ℓ=2w+4. Increase the number of evaluation points to l=Θ(KU(H+√n)/ℓ) for every bank. This raises the number of available data coordinates, **without** increasing the output dimension to Θ(H+√n). That distinction matters at n just above H.

One bank's transpose takes O(√n·l·poly(w)) steps. The total including all validation and resets is bounded by

    O(K n w + K² U √n (H+√n) w^a)

for an absolute a. Dividing by n² gives O(Kw/H+K²Uw^a/√H). Set B>2(a+A+b₀+3) to obtain uniform o(1). Each bank may use an address tree of depth w−2ceil(log₂ w)−c₁ and words of floor(w/3) bits. Its capacity is Θ(m/w²) while the K trees occupy o(q) states. The active length S=64ℓl fits if C>2(A+b₀+3), since K=O(w) and H is polylogarithmic. Integer rounding is harmless. All K copies of the fixed-width dictionaries and arithmetic control use O(K(2^(w/3)+poly(w)))=o(q) states. The short trie and threshold counters add o(q). The entire prelude thus fits in R12a's irregular prefix even when the prefix fraction is very small. No circuit lower bound or combined proof is assumed by these accounting statements.

For much larger K use the shared hidden short trie in [R20](cycle20.md) instead of traversing K separate short proposals.
