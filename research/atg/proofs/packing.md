# PI-31 · A polynomial experiment on a refuter's own answers

PI, Cycle 30. Work in v1. [R12a](../results/R/cycle12.md) pays for every lookup, simulation and candidate check. [R28a](../results/R/cycle28.md) motivates testing alternative witnesses. The following driver does not enumerate subspaces and has no width restriction. It distinguishes efficient lists from existential covers. All logs are binary.

## Statement

Fix an FP responder R and a deterministic multitape decoder D(F,t,v) running in n·polylog(n+2) time including all access, producing an assignment or failure. For a q-state query put w=⌊log q⌋. At each verified answer with formula F, length n>⌊w/4⌋, put

    t=min(w,⌊log n⌋),    M=t²,    r=⌊√t⌋,    b=⌊r/8⌋,
    l=⌈log(M+1)⌉,        H=⌊t/(8l)⌋,   e=⌊H/(2r)⌋.

Only growing t occur for large q. Use scales 1 through w, including unused ones. Set S(F)={v in {0,1}^M : V(F,D(F,t,v))}. The supplied assignment need not be D's output. Specify **any fixed polynomial-time rule** producing up to 2^b centers in {0,1}^M from the actual query, its response and the raw transcript of earlier queries and replies. Centers need not themselves decode. Pad to 2^b by zeros. All output lengths, including those with n≫m², are allowed.

There is a uniform polynomial-time experiment making at most 1+∑ r_t calls to R on actual q-state tables. For all sufficiently large q either it obtains a miss or it obtains r+1 verified replies at one scale such that the following hold in time order.

1. **Freshness.** Every seed in each S(F) has Hamming distance greater than H from every XOR of one center from each of any subset of the earlier lists, including the empty sum.
2. **Robust independence.** If the sets are nonempty and each of the first r is covered by radius-e balls about its centers, **every** transversal of the r+1 sets forms generator rows of a binary linear code of dimension r+1 and minimum distance greater than H/2. Even without coverage, the statement applies to any transversal whose first r rows lie in those balls.
3. **Packing alternative.** With an FP function oracle for NP search (equivalently using polynomially many SAT decision queries by bit fixing), one can replace the center hypothesis by the alternative that an earlier set contains more than 2^b points at pairwise distances greater than e. The additional oracle runs only outside the native machine. This version does not give a polynomial-time deterministic experiment under P ≠ NP.

A falsifier would need fixed R,D and a fixed list rule defeating this construction at unbounded q despite the quoted compiler. A lack of seeds is a possible outcome. If D directly interprets an assignment of length at most M, padding the response's satisfying assignment gives one exact seed per such occurrence. For general F the decoder might, for instance, compute a default assignment then apply changes at bucket locations specified by v. No useful seed is guaranteed for arbitrary F.

## Proof and accounting

Query the R12a compiler with an empty menu. Before each call install, separately per scale, the ordered lists of the earlier replies at that scale in fixed slots. Stop on a miss or as soon as one scale reaches r+1 occurrences. There are at most the stated number of calls by counting slots. Until the final call at most r lists per scale are needed. The short trie enforces n>⌊w/4⌋ on every verified response. Use a data string of length 2^w, padded with zeros, which is below δm for all sufficiently large q. The used bits are at most poly(w)·2^√w=o(2^w), even with separate whole-word alignment for each entry and all offsets. R12a's length header and padding are computable from w. Total compilation, calls, checking and list formation are polynomial in m for fixed R and list rule on the raw transcript of queries and replies. In particular only those raw pairs, of fixed polynomial size and polynomial count, need be passed to successive list computations.

A fixed trial parses r flags with b-bit indices and H fields of l bits. XOR the chosen entries from flagged earlier slots. Interpret field zero as no change and any index in [1,M] as toggling that position. Reject invalid fields. All combinations and corrections of weight ≤H are represented. Rows can be located by summing the slot widths for smaller scales and computing fixed offsets. Every row costs at most poly(w) sequential time, including fresh serial addresses and replies. The trial computes n by a binary counter. Since w can be comparable to n, unrestricted polynomial work in w would exceed the budget.

**Short-input layout.** Store lists densely in device words of ⌊w/3⌋ bits with each entry beginning at a word boundary. To read an M-bit entry takes O(1+M/w) word requests costing O(w+M) time in all, excluding address formation. At scale t the number of earlier scales is <t. It suffices to compute their offsets by adding products of O(log(t+2))-bit integers and shifted powers of two on O(w)-bit strips. If M≤w/3 use one word per entry. Otherwise w=O(t²) and elementary binary divisions cost poly(t). Length header and alignment divisions involve w-bit numbers with O(log(w+2))-bit divisor, costing O(w polylog(w+2)) by a streaming remainder. Reserve unused slots as zero. Copy a fresh base address and add each offset with O(w) bit operations per request. Counting w and n, reading r entries, corrections and all scratch work therefore cost O((n+w) polylog(n+2)), including returns to the start of the address strips. This uses t≤log n even at enormous n.

Run D and, on an acceptable output, emit the prescribed PI-10 frame for F and that answer. The trial time including framing and verification is T=O(n polylog(n+2)). The message has

    s = r(b+1)+Hl ≤ t/4+√t ≤ t/3

eventually. Hence 2^s(s+1)²(n+T)log(n+T+2) ≤ n^(4/3) polylog(n+2), strictly below R12a's c_D n²/(L⌈log(L+1)⌉) eventually, with L=⌈log(n+2)⌉. An accepted seed at distance ≤H is impossible. All access to old answers uses data installed **before** the new response, with no continuing validity of any earlier failure assumed.

In any nonempty subset of transversal rows take its latest row. Approximate all the other selected rows by their centers. Their total error weight is ≤re≤H/2. Freshness and the triangle inequality give weight greater than H/2 for the subset sum, proving both rank and distance. This works for every choice simultaneously. For the oracle version greedily ask for another solution at distance >e from every existing center. The predicate is NP, since D is fixed and the list explicit. Stop on exhaustion or on the first extra point after 2^b. Retain a packing certificate on overflow and continue with the truncated list, so the conclusion refers to the scale that actually fills. Empty sets are recorded separately.

## A common hard seed and a boundary

Assume P ≠ NP and a universally correct FP selector. At every q in any fixed polynomial window [(N+2)^a,(N+2)^(b′)] with integers 1≤a<b′ run the polynomial version alongside [D28a](../results/D/cycle28.md). The notation b′ denotes a fixed exponent independent of the list parameter b. For arbitrarily large N all queried programs across all scales and all q miss **one common satisfiable formula** X of size N, and none of the verified replies uses X. The same run can exclude any prescribed polynomial list of approximate predictions of X as in D28a. The cost is polynomial in N, with no uniform bound on the exponent across different R. For just the common miss and exclusion of X, the elementary [D22a](../results/D/cycle22.md) argument suffices. There is no such inference for the oracle experiment.

This yields a concrete obstruction to low-dimensional or low-distance recovery promises despite arbitrarily long replies. The conclusion is about seeds of a specified fast decoder. A selector can in principle choose instances with no such encoding, with many separated alternatives, or with widely separated seeds cheaply computable from their own formulas. Disjoint supports already allow large rank and distance with little computation. No aggregate lower bound for unrestricted FP or unconditional independence follows.
