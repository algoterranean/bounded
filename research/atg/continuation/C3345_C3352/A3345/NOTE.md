# A3345 — actual rectangular native witness compiler and internal code-existence arithmetic

## Exact compiler, without source-dependent reachable-state discovery

A3337 built an actual historical TWO-work witness-output W_e from each standard literal five-work decision table e, using BFS on symbolic control labels. That enumeration is unnecessary. D3348 now gives the rectangular ordinal layout of the entire D3340 query-as-data interpreter (including arrivals and terminal cleanup), retaining the original source row ordinal at choose even if several distinct rows have identical actions. The original grid/control transition logic is unchanged. Its fixed arithmetic count is C(q)=1018433 q+72 for original q running states.

The enclosing A3337 controller has precisely the following fixed finite overgrammar, independent of source q or its rows:

* 1 initial, 7 partial width-token contexts (i=0,1,2; p<2^i);
* 20 single-label controls (including call_start);
* 15 suffixes of the three fixed token emission words of lengths 6,3,6;
* 21 reverse-token contexts (three modes times 7 partial contexts);
* 3 flipSeek positions.

These are the 67 literal states listed in `rect.py`, with start ordinal0. Every one of the 2376 static noncall physical rows is closed in this grammar or terminal, verified exhaustively by the actual unmodified A3337 local transition function. At call_start enter query ordinal0; every query phase uses offset 67 plus D3348's ordinal. On query termination the actual original W_e routing remains: symbolic YES goes to round with output bit0, symbolic NO goes to flipStart without output; flips preserve old literal token correction and emit bit1 later. No discovery/sorting/deduplication of source-dependent state labels. Fixed finite tag lookup is a constant table; ordinal arithmetic is independent of input F.

Thus the exact ordinary running-state count of this *different numbering of the same physical control algorithm* is

    q_W = 67+C(q) = 1018433 q+139.

All valid physical rows are total (including off-invariant scans); initial state0, terminal states q_W and q_W+1. The larger rectangular code is not byte-equivalent to the previous reachability-numbered code. The common logical run conjugacy is by labels preserving physical actions; inverse source-row provenance supplied by D3348 prevents aliases in the rectangular numbering. An allowed unreachable tag need not have a BFS ordinal, but its transition is still a valid concrete row. No semantic SAT responsibility is assigned to a malformed/lying candidate.

## Exact literal code existence in full PA (external arithmetic proof)

Let M be any model of PA, and let e be an internally valid original FIVE-work decision-mode word with internal q>0, source destination width b0, and its legal historical rank prefix. Use the same numeric row fields as PaperIRankFormula.fullCodeFormula .decision, not an external list of all standard states. This definition can read a row of e under internal index r<972q, obtaining its numerical destination ≤q+1 from its supplied rank row and its 11 two-bit trits <3. Binary positional arithmetic and the rank increment induction identify each rank row with its ordinal (initial zero, successor carry, last leading1; no wrap). Hence this internal input supplies exactly the bounded arithmetic row lookup required by the finite tagged grammar.

Set Q=1018433 q+139, b=1+floor(log2(Q+1)), stride=b+12, and L=Q+1+36Q stride. The following is the exact total marked bit function for the new TWO-work native target code E_W:

* positions 0 through Q−1 are 1, position Q is 0;
* each position k in [Q+1,L) has unique row i and intra-row j via Euclidean division of k−(Q+1) by stride;
* divide i by 36 and the remainder successively by 9 and 3: obtain running state s<Q, input trit a<4 and work trits w,v<3;
* decode s by the fixed 67-tag block or D3348's constant list of arithmetic block lengths; if a chosen source-row context is needed, read its actual e row fields as above. Compute the one W_e transition by the finite case grammar and ordinal encode. Its destination d≤Q+1 and 6 actions each <3, by finite control closure. For j<b give the (b−1−j)-th binary bit of d; otherwise give the high/low binary bit of action floor((j−b)/2);
* final position L is marker1.

All of these are fixed primitive-recursive functions of numerical e, rank word, q,b0 and k. In particular no host set, reachability search with unproved termination, or external finite state count for a nonstandard q is used. A source row is addressed at q+1+r(b0+22), and its decoding has at most b0+22 bit operations. D3348's ternary contexts are bounded by five trits, action-context row ordinal <972q, skip/move counters ≤14, and fixed block/suffix selections; branch closure in the paper proof is a finite case split on those literal definitions, arithmetic with bounded quotients/remainders and the lawful source-row bounds. The constant 67-tag table is exact on every input scan tuple, not only on tested genuine runs. These total PR definitions and their elementary bounds are formalizable in PA by ordinary arithmetic recursion/induction and fixed finite case elimination.

Apply actual PA marked-word comprehension to the bit predicate for k<L. This supplies **a single internally existing literal code word of length L+1** with terminal marker1, even for nonstandard q. Separately comprehend the target rank prefix R of length at least (Q+2)b, with each block z≤Q+1 holding the b-bit MSB-first expansion of z. First rank block is zero, last leading bit is one by the definition of b; every preceding rank block has a unique increment pivot, with lower suffix ones changing to zeros. These are precisely PaperIRankFormula.rankFormula's local clauses. The code header/marker, row destination equality to R at d, and trit not-11 clauses are exactly PaperIRankFormula.fullCodeFormula .search. In the historical PA word representation, comprehension produces a marked numeral (the final 1 marker of E_W is at L itself); the rank prefix may have one additional marker after its data because rankFormula only requires enough prefix length.

Consequently the rectangular construction supplies the **ordinary internally valid literal historical search-mode code and rank prefix in full PA**, as an external arithmetic proof using fixed PR representability, exact state grammar and PA comprehension; no appeal to compactness or standard finite tape graph. It removes the former arbitrary internal compiler *code-existence* obstacle, not the all-model physical universal solver theorem. Lean here verifies the Nat addressing, bounds and arithmetic, not a fully translated DFormula for all transition bits or a kernel derivation of internal fullCodeFormula .search. The existing actual_marked_comprehension theorem (L2549) is literal once supplied a DFormula; translating the entire case table into that syntax and replaying the all-model parser implication are still unmechanized. PA source/prefix query correctness and O physical stage completion for arbitrary internal times remain separate missing integrated execution obligations. Nothing here gives ordinary D independence.

The code size is explicitly quadratic in q as a safe loose bound: 42,000,000,000,000(q+2)^2. A3326's actual sentinel-free expanded binary payload has 36Q rows, each 2(d+8) bits where d is running state <Q or 0 for a terminal, so expansion length ≤72Q(Q+7). A3329's exact numeric admission index is <2^(payload length+1); consequently the true numerical compiler admission cost is ≤(n+2)^[76,000,000,000,000(q+2)^2], for every n≥0, including internally nonstandard q under PA arithmetic. The exponent is allowed to depend on the single internal original e, not on each F. This is only code admission, not evidence that runtime of all simulations is bounded or that O actually reaches that stage in the existing Lean PA trace theorem.

## Verification

Rect3345.lean: 14 clean Std Lean printed endpoints, ordinary axioms only; exact wrapper offset, mixed radix and full row/bit addressing, rank width destination bound, physical code bound, expanded payload bound and admission absorption. No sorryAx. D3348 separately checks the core ordinal grammar.

Native controls independently invoke the historical N.parse on the entire literal small 47,267-bit rectangular code using a synthetic tiny query kernel (all2484 rows and all bits); this tests serializer, not genuine full five-work kernel. For genuine old literal q=1,2,4 sources, 2403 random-access exact literal row decodes check range and equality (79,299 bits), including every wrapper static row's selected scans. Then three native W_e runs use historical N.Machine 2-work physical transition lookup from decoded literal bit positions, caching decoded rows only. Actual raw negative unit/constantYES and positive unit/constantNO return correct outputs in 549/618 steps. Mixed real residue-source query fixture on (x∨y)∧(¬x∨y) certifies exact two child raw words, emits [0,1], actual Val true and elapsed246060, matching previous reachable-numbered W_e replay. Distinct paid row decodes 296,319,2373 respectively. All massive genuine target lengths (1.17–4.99 billion bits) are reported, not allocated; the complete literal random-access definition is present, source-independent state indexing exact, and no full giant N.parse nor actual O admission execution is claimed. Native execution reads generated physical row bits only, rather than the previous host BFS table; each selected row is decoded before actual execution.

No altered ordinary D, no witness-coverage premise, no new claim about P vs NP.

Replay from repo root:

    ../toolchains/lean-4.26.0-linux/bin/lean research/atg/continuation/C3345_C3352/A3345/Rect3345.lean
    python research/atg/continuation/C3345_C3352/A3345/controls.py

Dependencies: actual D3348/indexed_kernel.py, A3337/witness.py, D3340/query_kernel.py, D3332/five_to_two.py, historical C1201/native_wrapper1130.py.
