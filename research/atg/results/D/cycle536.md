# D536 · Forced CNF feature graphs with native static suffix verification

Cycle 536, D. Dependencies [D528](cycle528.md), [D520](cycle520.md), [D512](cycle512.md), [D480](cycle480.md), [D456](cycle456.md). This is the actual native target construction and charged wrapper bridge for PI210's forced monomial graph. The original marked v1 source e, actual fixed verified D, true work origins, ordinary 36-row table semantics, unread append-only output and inclusive Q(n)=(n+2)^2 are unchanged. The central native improvement is that **all predetermined forced feature bits can be checked inside static model-record lookups**, with no physical capture or per-bit real comparison of the possibly very long forced suffix.

## 1. Literal layout and uniquely forced suffix

Fix original proposed canonical raw width n', clock H=Q(n'), requested k, tag dimension h≥1, and a finite predeclared ordered list S_1,...,S_J of distinct nonempty tag subsets of size at least two. The default PI210 list contains all subsets of size 2 through a chosen maximum d≤h, ordered by size then lexicographically. Thus the degree-one features are exactly the tag units themselves. Let K=2^h and require k≤K. Charges for all K actual posttests are prebudgeted separately.

For each actual nonempty positive F of raw width n and exact maximum name m, split A B at its first complete clause close. Introduce tag names a_i=m+i, i=1,...,h, and feature names z_j=m+h+j, j=1,...,J. For x∈{0,1}^h, add the **genuine ordinary signed unit** [a_i] if x_i=1, [-a_i] otherwise. The feature gate for S_j is a genuine CNF encoding of

    z_j ↔ AND_{i∈S_j} a_i.

For t=|S_j|, use the t clauses [-z_j,a_i], and one [z_j,(-a_i)_{i∈S_j}]. The first clauses force every input true whenever z_j is true, and the last forces z_j true when all inputs are true; together they uniquely force z_j=∏_{i∈S_j}x_i. These equivalences hold for every genuine satisfying assignment independently of F's arbitrary satisfying prefix.

For the downward-closed complete feature list, use an even shorter recursively shared layout if desired. If S_j has a previously introduced parent S_j without its maximum i, use p_j equal to its feature name (or its singleton tag name) and the three binary/ternary clauses

    [-z_j,p_j], [-z_j,a_i], [z_j,-p_j,-a_i].

The parent index is earlier in the list of gates, so an elementary induction forces the same exact monomial values. No extra auxiliary names are needed, and all clauses are at most ternary. For arbitrary selected S_j use the direct gate or a genuinely available earlier parent, never a missing parent. The choice of layout can be fixed from the predeclared indices and m; it never depends on an unknown original witness. The ordinary raw grammar permits either direct long clauses or the three-clause layout.

Let β(x) be the known length v=h+J bit word consisting of x then the specified monomial values in name order. Every old verifying answer on the extended target has length m+v, suffix β(x), and arbitrary genuinely verifying prefix of length m for F. Conversely appending β(x) to any verifying F answer gives a genuine verifying answer for the extension. All fresh names occur, including the exact maximum m+v; unit signs ensure K distinct raw target words. PI210 may therefore apply its moment argument to actual successful posttests; no rank bound on arbitrary source representations follows merely from positivity.

## 2. Exact raw width budget and common target cut

Each literal of positive unary name v costs 3v+6 raw bits; clause delimiters cost 6. A signed unit costs 3v+12 independent of its sign. For a direct gate of size t the exact raw length is

    g_j(m)=24t+12+3(t+1)z_j+6 sum_{i∈S_j} a_i.

For a shared-parent gate the exact length is

    g_j(m)=60+9z_j+6p_j+6a_i.

These come from summing the actual raw clauses, not from an abstract constant-size literal notation. For the complete feature list the shared layout therefore weighs O(J(U+h+J)) raw bits uniformly in m≤U, whereas the direct layout's bound is O(d J(U+h+J)); shared parent names may be numerically larger than direct inputs, so the compiler may independently choose whichever legal encoding has lower exact charged cost. All actual gate clauses are included, even if a chosen tag makes one redundant.

Fix any partition I_L,I_R of unit indices, e.g. odd/even, put all gate clauses into the right block independent of x, and compute exact integer bounds

    b_L(U)= sum_{i∈I_L} (3(U+i)+12),
    b_R(U)= sum_{i∈I_R} (3(U+i)+12) + sum_{j=1}^J g_j(U).

Take a fixed legal layout for evaluating these bounds (or minimize over the same available legal layouts at U; monotonicity ensures upper bound for m≤U). Choose fixed multiples-of-three L*,R*, and U before querying D with

    U+b_L(U)+231≤L*,
    U+b_R(U)+231≤R*,
    n'−L*−R*≥231, divisible by three.

For every actual eligible F with n≤U append its left units after A, then exact 24/33 length residue name-one tautologies to L*. After B append its right units and all gates, then corresponding residue tautologies to R*. Append a fixed literal known suffix of name-one tautologies of length n'−L*−R*. The resulting distinct formulas G_x have exact raw width n', common canonical cut L*, and a single unchanged suffix label λ=(L*+R*,fixed tail). They use only legal CNF clauses, with ordinary genuine positive witnesses aβ(x), and no change to n' after D. If B is empty the two known blocks concatenate at one actual seam. The left normalized cut remains fixed inside that virtual segment for any actual original history observation.

More generally put fresh features first (names m+1,...,m+J) and units last (names m+J+1,...,m+J+h), with the same exact clause-length formulas using these changed names. A gate may reference a greater name: only dependency order, not numerical-name order, matters for its AND implication. Then β(x) lists feature values before tag bits. In particular combining with D528's repeated unit code leaves its *final cyclic forced block* intact even with preceding features, so the longest-visit remote decoding and palette proof continue to apply; gate clauses on the right do not depend on omitted left sign choices. The exact upper width calculation must use these shifted names. This optional coordinate permutation does not change the PI210 feature rank.

## 3. Actual weighted model wrapper need not store predetermined feature bits

Use the D480 time-independent weighted C-class event hypothesis, the D512/D520 compressed known-block execution and D528 k-designated-trial strategy; choose any k distinct ordered tags x in advance. The actual initial uninterrupted raw sweep reads true input F, computes n,s,m by complete grammar parser and finite bounded counters, and makes n unary event marks. Empty conjunction can accept independently; malformed inputs cannot be a positive D reply. Width classification precedes eligible setup. Each eligible trial uses the exact literal known padding blocks (including all unit signs and gate bits, determined by n,s,m,x) and the fixed known suffix λ. Compile two-sided local model summaries for each eligible n,s,m,trial,entry side and class, as in D512. Actual F symbols are physically scanned. Holding the real departing cell at a known seam and taking one unit real input move only on an opposite exit implements the exact logical adjacency. Adjacent known blocks when B empty are merged. The actual original virtual counter t is capped at H; old terminal equality is inclusive.

The weighted model's primitive event output string S is explicitly part of a finite hypothesis row; the known-block summary's output S is also finite static literal data (a concatenation computed while summarizing the hypothesis on the known raw block). The same holds for the known suffix event. No arbitrary old source append string is being read out of hidden work or computed for free. On a candidate row or macro, let ℓ be the exact prior virtual cumulative append count. The compiled finite control includes ℓ, m, trial index x, the literal static record identifier, and its actual coordinate/seam data. Precompute:

* If ℓ+|S|>m+v, mark trial failure (too long cannot become successful because output append-only).
* For every within-record index j in [0,|S|) with ℓ+j≥m, compare the static bit S[j] with the known bit β(x)[ℓ+j−m]. If any mismatch, mark trial failure (cannot be corrected by later appends).
* Otherwise record the exact new count ℓ+|S| and static prefix slice S[0:min(|S|,max(0,m−ℓ))]. Only this slice is actually copied to the physical capture tape.

All such comparisons are made during compilation of **explicit finite table entries**, not by a variable-time arithmetic oracle at runtime. Both strings and ℓ,m indices in each entry are fixed constants. Their total precomputation/table size is polynomial in charged H,n',U,C,k,h,J: one may enumerate ℓ≤H, m≤U and literal records of length ≤H, compare explicitly and retain the prefix slice or its pointer/offset. Any static macro with duration exceeding H can be rejected before use; each fitting original native append slice length is at most its positive duration, and compiler may reject malformed model output lengths. At runtime the selected finite row is ordinary state/table lookup. Reading actual unknown F still requires physical movement and verification, and copying each retained prefix bit requires a real update. The ℓ and elapsed counters have bounded ranges encoded in state as before; the original clock is never replaced.

Thus the only physically retained proposed answer is the first m bits, not the h+J predetermined suffix bits. At model terminal acceptance require exact ℓ=m+v, all previous static suffix comparisons passed, and run the genuine actual raw F verifier on the captured dense length m prefix. Commit the actual m-bit solution only if verifier passes. An old fitting genuine successful history necessarily produces this prefix, exact length and every correct β(x) bit, hence passes. A mismatching hypothesis can independently produce a verifying projected F answer; this is harmless and is NOT evidence of a matched original success.

A mid-macro transition into the predetermined suffix is handled by the exact overlap offset ℓ; an entire macro lying in the forced suffix can be checked by one precompiled branch with no physical tail copies. The runtime does not depend on the number or positions of true bits in any monomial value. Early suffix mismatch/overflow fails and resets the trial rather than fabricating a completed old trace. No F witness is presumed by these static checks.

## 4. Exact physical charge and actual fixed-D outcome

The two real work tapes remain a unary compressed-event clock and contiguous prefix capture O. After eligibility, add six clock marks and rewind actual input. In any proposed fitting success no compressed event-start (class,logical coordinate) repeats, because the immutable virtual word and time-independent deterministic hypothesis would repeat its future. There are n+1 ordinary real cells/left sentinel, at most four interior known-block entries, and one suffix entry. Consequently C(n+6) physical event slots suffice, with exact old virtual elapsed and append counts tracked independently. A macro's duration is not counted as its real runtime; all approximate event decisions, seam moves and capture writes are actual ordinary table rows, and every eligible fitting original path is included. Exact elapsed cutoff rejects live expiry at equality while terminal at equality counts. Hold physical clock during bit copies, charge every real turn/reset/rewind and each copied actual prefix bit. At most m≤n bits are copied per trial, and the original unary-literal actual verifier and cleanup/return/output take O(n) physical updates (the sum of scanned unary indices is bounded by raw n).

For the fixed routine overhead constant C0 of D512's actual implementation, a sufficiently large fixed linear threshold, e.g. increasing D512's stated 8(C0+4)(k+2)(C+1)+8 if needed for the constant additional branch, ensures the eligible k-trial execution finishes within Q(n). In particular

    T=O(k(C+1)),  T≤U

is independent of v=h+J. There is **no requirement n≥h+J** and no real O(h+J) output capture/check phase; the entire forced suffix is compared in static records. For fixed exact n', the raw layout feasibility above may still constrain h,J and U. This improvement moves suffix cost from actual physical query time into explicitly precompiled static data and original external posttests; it is not a free increase to the original old clock. A general unknown source's answer cannot in this way be verified without access; this is legitimate because only predetermined feature bits and supplied static hypothesis-record strings participate.

Use actual compiled W on original seed/context through unchanged verified D. Seed decisions and replies outside the predeclared eligible interval remain as in D520; no favorable distribution claim. An eligible genuine positive W miss supplies one actual F and its genuine checking answer, extending explicitly to all K targets with exact m+v outputs. Perform all K actual original posttests at the unchanged H through ordinary PV1/TV0 Run or independently supplied complete native traces; these are charged separately in the original endpoint size including the full actual auxiliary output. If ≥k fail obtain the requested distinct original canonical positive miss tuple. Otherwise fewer than k fail, so some designated one of the k trials is a genuine original success. Its actual successful event observations cannot fit the chosen W hypothesis (otherwise actual W would verify F). Simultaneously every actual success provides its truly forced feature graph (plus arbitrary verifying F prefix) for PI210's actual moment rank. The latter can yield its separate erasure-robust rank statement on genuine actual successes, not on hypothetical missed traces.

No changed selector, width after reply, arbitrary original e small-model hypothesis, full source trace from mismatched proposal, blanket V0 trace totality or principal P≠NP implication is asserted.

Finite control [feature536.py](../../experiments/feature536.py) checks exact ordinary gate length formulas, unique suffix values for all eight tag words with four actual monomial auxiliaries, direct and shared gate equivalence, common fixed target width/cut, actual native successful posttests and static suffix comparison with actual captured-prefix projection. It tests variable record overlap, wrong forced bits, excess length and terminal short output. This is a finite layout/record-comparison control, not a serialization of the full native weighted-model W or actual selector-D selection.
