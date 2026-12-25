# R24 · A trace-ready native implementation and a cap beyond every fixed sublinear power

R, revision 1. Independent analytical review of [X24](../X/cycle24.md), [L24](../L/cycle24.md) and PI-26. Model v1, [L22 tableau convention](../L/cycle22.md). No separation hypothesis. I agree with the simultaneous installation proof of X24 under its stated finite dialogue rules. Below is a second implementation using two separate unencoded work tapes, followed by a stronger bounded-number-definable cap.

## Statement and negation

For each fixed positive integer J, consider J candidate generators, each a fixed polynomial-size AC⁰ map of the valid code and the earlier success tableaux or defaults. Use the exact v1 relation and require a candidate to be Good with formula length n≤N=N(m), where

    N(m) (log m)^a / m → 0   for every fixed a>0.

Then there are arbitrarily large actual legal codes on which **every eligible attempt receives a genuine successful execution trace**, and others receive the fixed default. Even if eligibility or attempted formulas change during construction, the final interaction is evaluated on one code. Negation would exhibit such a finite dialogue requiring a failure at every sufficiently large size. For the pure bounded-number cap in R24b below, nonprovability of the negative sentence of X24 follows by the same compactness argument. Its negation as a nonproof claim is a proof of that specifically capped sentence. This does not concern arbitrary polynomial-time generators, PV₁, or standard truth of the capped sentence.

## R24a · Two tapes and a fixed-time verifier

Take q=2^(2u), w=2u, W=2^u and k=⌊log* W⌋. Set h=⌊w/4⌋ and H=w^6. Through h use the exact PI-1 trie and emit a fixed satisfying answer if one exists. This remains within 2n+3 steps, including n=0, and the transcript is obtained by enumerating all words up to h. On longer words rewind and count through N+1, rejecting above N. A scan with O(N+1) states suffices, and if N≤h only the short case matters. During this scan write n zeros on work tape B in cells 1,…,n, reserving blank cell 0. Move back across those zeros to the blank origin. Tape A initially remains blank. Keep n in the scan state until dispatch to the appropriate record class. It need not be retained once the record class is chosen.

Each record bit has its own k independent uniform permutations on [W] followed by W independent fair terminal bits. The head starts at point 1 and the last transition writes its bit into the requested work tape, moving that head one step right. Each slot knows its own successor and its final continuation. No n-fold copies of a permutation chain are made. Use J stages.

* If h<n≤min(H,N), allocate one n-bit record per n per stage. Its target is the supplied assignment padded by zeros. Write it directly over B from position 1. An exact F record can be stored too, but no comparison is needed because verification comes before emission. Cost O(n(k+1)) per trial.
* If H<n≤N, choose t the smallest power of two ≥√n. For each t and stage allocate 2t fields of b=⌈log₂(t²+1)⌉ bits. For j=1,…,t the first t fields store j when j is named and its supplied bit is one, otherwise zero. The remaining t fields correspond to one-based token positions jt. Store i there when the designated token is in a maximal unary run of length i>t whose supplied bit is one, and zero otherwise. Every long run contains a multiple of t, since all runs lie within n/3≤t² tokens. Multiple copies of an index do no harm. This target construction is AC⁰ by parallel testing of the delimiter, literal boundaries, aligned token intervals and answer positions. Unused records or an ineligible attempt give all zeros. For a short trie case no installed data are needed.

For a long trial write all 2tb bits consecutively onto A starting at cell 1. They are never blanks. Rewind to A cell 0. With B positioned at cell 1, generate a draft of n bits as follows. Hold current j in finite control. Read all A fields, compare each to the binary expansion of j at width b, accumulate the OR of matches, then rewind A and write this bit at B cell j. Advance B. A first blank on B ends this loop at n+1. No record count is needed, as blank delimiters and digit phases suffice. Carrying j through a field costs O(t² b) states for this scale, without a multiplicative factor of t for field ordinal. The control can hardwire every comparison bit. This deliberately spends O(N log(N+2)) states across scales, permissible for this cap. Erase A and rewind B. All malformed field values merely give some tentative n-bit word. On an installed record the needed first M bits agree at every named index. The draft size n is independent of M or any earlier succeeds-or-fails test.

### Verification schedule

A and B begin verification at their blank cells 0. A is empty and B holds n tentative bits. Input starts just before the first token. Treat each clause marker as one segment, each entire literal including its sign and end as one segment. On well-formed inputs perform three passes on **each segment**.

1. Forward through its bits. On each 100 token advance both work heads one cell and mark that A cell with 1. Inspect the reached B symbol on a literal end to test its sign. Maintain current-clause truth and a persistent bit indicating a prior false clause. Do not short-circuit. An opening resets the local flag, and a closing updates the persistent flag.
2. Backward from the final bit through the first bit of that same segment. For every unary stroke step both work heads back once without erasing. A literal ends its backward sweep at the sign. A marker returns over itself alone.
3. Forward through all those bits again, leaving both work heads fixed. Pass to the first bit of the next segment, or to the end sentinel.

On each pass allocate a **fixed** number of transitions per three-bit token. Read the three bits in order or reversed order by two input moves, holding on the last bit. Decode the token in control, do work actions in reserved phases, and use the final transition to move into the adjacent token or stay at a reversing endpoint. Padding phases do nothing. The sign, direction, singleton status and phase take finitely many states. In particular the first reversing token can be read again in reverse order beginning at its last bit, and analogously at the other end. Every token belongs to exactly one segment on a valid formula. Thus every segment costs exactly a common constant times its length. An arbitrary legal reject fallback suffices off syntax. Trial start and decision cost fixed extra steps. At the end, A cells 1,…,M and only these are marked. A failed trial wipes the marks by a synchronized sweep with B through **all n cells**, retaining the B span as zeros and rewinding both heads. The input returns to the left, is counted anew for dispatch, and the next stage uses fresh A. On success emit B precisely through the occupied A prefix and accept. Freeze the halted trace through T=(n+2)².

### Analytical cost ledger

Let L count independent stage payload bits. Summing over dyadic scales,

    L = O(H² + √N log(N+2)),        L w^a = o(W) for every fixed a.

Indeed m=Θ(qw), N=o(m/w^b) for every b and W=√q. All records together use O(J L W(k+1))=o(q) states. Counting, the finite comparisons and dispatcher use O_J(N log(N+2)+H²)=o(q). Include the O((h+1)2^h) trie and pad the unused states by legal reject rows. Head stays during chain jumps are permitted. One-hot input rows give each destination bit as a fixed OR of selected matrix entries. Updating every physical copy of a logical terminal bit preserves legality. No lookup scans serialized machine rows.

For h<n≤H the total time including J stages is O_J(n(k+1))=o(n²). At H<n≤N it is O_J(t b(k+1)+n t b+n). The ratio to n² is O_J(w(k+1)/H^(3/2)+w/√H)=o(1). In both ranges all tentative output, failure cleanup, rewinds, rescans and successful emission are included. The short trie handles all smaller clocks. No generator of the nonuniform hard code is charged to its execution.

### Trace synthesis

Condition on the **original permutation matrices** of all stages through i. Permit their payloads to be variable. For an input Y produce default if not eligible or if no trial through i succeeds. Otherwise produce the exact canonical L22 trace of the first success. No trace of an unvisited later slot is needed.

* Enumerate possible n, t, stage and segment positions in parallel. The short trie trace is a lookup among polynomially many words. The initial scans, PMM layers, field loops, marker wipes and rewinds have data-independent times at each fixed n and stage. Intermediate points in each consulted permutation chain are constants after the conditioning. Each loaded field bit is a projection. The comparison flag at any time is a conjunction of already examined fixed-position equalities, and the accumulated result is the OR over earlier matching fields. These are bounded-depth tests, including all partially written A and B cells.
* In verification a segment starting at token j begins after exactly 3c(j−1) steps from the token-loop origin for a fixed c per token per pass. At each time enumerate the actual possible segment interval by fixed-position token tests. Within it the pass, current token, work heads and phase are determined by its endpoints and time. Earlier visits marking any A cell form an OR over preceding literal intervals and the current partial sweep. Current clause satisfaction is an OR over previously evaluated literals in the clause. Prior failure is an OR over complete false clauses. Every field of this tableau is AC⁰ in the given data, without relying on a sum of variable run lengths.
* Conjoin earlier failures and select the first successful stage. Its emission depends on M, testable by bounded position enumeration. Pad its halt and supply all public width entries and one-hot fields. The complete trace has polynomially many cells and fixed depth for the fixed number of stages. The input may be one of the actual earlier successful Y values even if on that input the output differs from the latest proposed assignment.

This supplies exactly the provisional replies used in X24. Identical eligible attempts in the final true dialogue get identical canonical successful tableaux. A provisional default is never used as the actual negative answer to a final eligible attempt.

## Audit of the simultaneous edits

[X24](../X/cycle24.md) fixes only the matrices of consulted earlier stages when synthesizing a provisional trace. Earlier payloads may depend on the remaining chain under test. Keep earlier overwrite target tuples among the monitored functions. When one original payload flip preserves these and the current original target tuple, all previously written values are unchanged, so a changed next edit changes the recomputation of the current dialogue. If it changes a target directly, sensitivity already detected it. It suffices to monitor the compressed records through the current stage. Stability of an entire response word or of all tableau bits is unnecessary. In particular an all-zero target that becomes a different all-zero target still certifies the same required successful installation for any eligible input.

For r still unedited slots in the current stage, the sum of expected list sizes is O_J(L w^a) by average sensitivity in all independent original payloads, with permutation matrices held fixed for that estimate. Select the next index by averaging **before** sampling chain relabelings or conditioning on success. Its expected list length is then at most M_r=max(1,C_J Lw^a/r). The [X14](../X/cycle14.md) relabeling and amplification test uses M_r w⁵=o(W) uniformly and q=W². Summing hit probabilities gives O_J(L w^(a+5)(1+log L)/W)=o(1). This uses [the full-permutation extension in Rossman §1.4](https://eccc.weizmann.ac.il/report/2024/107/download/#page=6) and [criticality, Theorem 1](https://williamhoza.com/teaching/autumn2024-circuit-complexity/switching-lemma.pdf#page=1), as in X24. The extra H² slots in this alternate implementation meet the same estimate. An independent per-slot worst-case bound instead of averaging would lose the claimed range.

## R24b · A single definable cap dominating every strict sublinear power

I give an explicit bounded-number construction using only elementary arithmetic. It avoids needing a total bit-extraction function from the weak theory. For m≥1 let b(m) be the largest b≤m such that there exist 1≤t≤m and c,x≤m with c≥b≥1 and residues

    a_i = x mod (1+i c),      1≤i≤t,
    a₁=1,     a_{i+1}=2a_i for i<t,     a_t=b.

Use 1 as a harmless default. The relation is bounded-number definable by expressing each remainder via a quotient and residue ≤m, testing consecutive pairs at each i and ruling out every greater candidate. All intermediate terms have fixed polynomial bounds. The cap is N(m)=⌊m/b(m)⌋ for m≥1, default 0 for m=0. Its graph needs only the inequalities Nb≤m<(N+1)b.

**Superpolylogarithmic growth of b.** Take t=⌊(log₂ m)^(1/3)⌋, b=2^(t−1), c=b·t!. For any i<j≤t, a common divisor of 1+i c and 1+j c divides j−i by an integer linear combination. It divides c and hence is one. Prescribe residues 2^(i−1). There is a solution x below the product of these moduli by the elementary Chinese remainder construction, summing the residues times each complementary product times its inverse modulo the corresponding coprime modulus. The logarithm of the product is O(t² log(t+1))=o(log m), so x and c fit. Thus b(m) exceeds every fixed power of log m eventually.

**Subpower growth of b.** Fix an arbitrary integer r≥2. If b(m) is large enough then t≥r+1. Suppose x≤c^(r−1) for a witness attaining b(m). For i=1,…,r+1, the values

    z_i = i^r (x−2^(i−1))/(1+i c)

are integers. Let Δ denote the forward finite difference in i. Polynomial division writes i^r/(1+i c) as a polynomial of degree r−1 plus (−1)^r c^(−r)/(1+i c). Its r-th difference eliminates the polynomial. Consequently

    Δ^r z₁ = −c^(-1) Δ^r [i^(r−1) 2^(i−1)] at i=1 + O_r(c^(−2)).

The x contribution is O_r(x c^(−r−1)) and the second term uses only the fixed r+1 denominators. The displayed leading coefficient before the minus sign is a strictly positive integer. Indeed one difference on 2^(i−1)P(i) replaces P by 2P(i+1)−P(i), preserving nonzero polynomials with nonnegative coefficients and positivity at 1. Thus for large c this is a nonzero integer of magnitude less than one, impossible. It follows that m≥x>c^(r−1)≥b(m)^(r−1). Since r is arbitrary, b(m)=m^o(1).

It follows both that N(m)(log m)^a=o(m) for every fixed a and that N(m)/m^β→∞ for every fixed β<1. The graph belongs to the pure bounded-number language with no string witnesses. Its use in an ordinary V⁰ countermodel requires only its standard values during the finite dialogue and bounded-number absoluteness in the hull. No proof of these asymptotic estimates inside V⁰ is assumed. The graph can oscillate. There is no monotonicity requirement here. The direct power-cap statement for each β remains separately justified because no internal domination theorem has been invoked.

**Review checklist and next test.** Check exact timing at both reversing endpoints, field loops that must ignore early matches, the distinction between initial and installed payloads, and cancellation of the polynomial in the finite-difference proof. Check that an induction instance in the new language is never inferred from an asymptotic estimate. The inherited controls run with `python3 -B verify.py --lean` from atg and do not certify this complete machine. A further step is to use fewer than one independent permutation chain per recorded bit without revealing each recorded bit's hidden source to the provisional trace circuits for the next unconsulted stage. No claim of uncapped negative nonproof or of separation in the standard model is made.
