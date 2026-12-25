# D608 · Internal row-projection proof for the streaming marked W_short

Cycle 608, D. Endpoint-directed verification following [D600](cycle600.md), [L22](../L/cycle22.md), [Z32a](../Z/cycle32.md), [PI-89](../../proofs/induction65.md), with R606's packed streaming recurrence and L604/E605's actual PV definition work. Original table semantics unchanged: all 36 rows/state, actual marker/row offsets, true input sentinels and work origins, unread append-only output, actual terminal row included and frozen tail, arbitrary genuinely verifying assignment, inclusive Q(n)=(n+2)^2. The result below is a **paper proof in S¹₂(PV), with universal conservation to PV₁ for the fixed definitional extension**, not merely external equality of Python algorithms or an authenticated bare derivation in a proof checker.

## 1. Exact statement, including malformed-input precision

Let Good, Valid, Trace(e,y,z) (full L22 trace P_T), Succ(e,y,z), Run(e,y) and W_run(e,y) be the original Z32a symbols or their fixed conservative definitions. Z32a gives bare full-trace totality

    Trace(e,y,Run(e,y))

and defines

    W_run(e,y) ↔ Good(y) ∧ ¬Succ(e,y,Run(e,y)).

R606 fixes a packed numeric streaming state Snap(e,y,u) by bounded recursion on notation, executes exactly min(|u|,T) old update opportunities, and freezes after native halt or after reaching T. The state used for W_short is Snap(e,y,B(e,y)) with |B|≥T. Define Good_short, Valid_short and the final output verifier by the exact R606 parser/field checks, and W_short as Good_short and not verifying Short success.

There is a fixed PV row projection Proj(e,y,z,i) from a checked original full row at time i into the canonical R606 numeric snapshot format. The claimed internal universal lemma is

    Good(y) ∧ Trace(e,y,z)
      → Snap(e,y,u) = Proj(e,y,z,min(|u|,T)).             (1)

Every live or frozen row of any checked full trace, not merely Run's designated row, is included. Good ensures the frame extraction and n are unambiguous. If the two definitions use exactly the same default extraction on malformed y, (1) also holds without Good. L22/Z32a paper says take n=0 on malformed pairs; a new parser might retain a structurally framed F even when its proposed assignment fails Good. We do not silently identify two such irrelevant defaults. Shared extraction or equality on malformed rows is an extra definitional obligation for the stronger all-y row lemma. The actual endpoint equivalence below is **unconditional in e,y**, because both Good tests reject malformed/nonverifying pairs before witnessing. No need to assert an unproved row alignment on a rejected pair.

The theorem needed for the actual type is

    PV₁ ⊢ ∀e,y (W_short(e,y) ↔ W_run(e,y)).               (2)

Here “PV₁” means the same original numeric presentation plus the fixed conservatively defined R606 helpers, provided their actual definitions and bounded-recursion formation proofs are supplied. It does not license an arbitrary independently named predicate with standard extensionally equal behavior. §§2–5 prove the universal open equivalence from the actual recurrence equations using S¹₂(PV) induction and the Z32a conservation theorem.

## 2. Packed representation and bound proof

Use R606's exact notation a=e+y+255, A=|a|≥8, C=(|y|+2)^2, b=2A+4 and

    B = smash(smash(a,a),smash(a,a)),
    |B| = (A²+1)^2+1.

All offsets below are low-end bit indices of the packed natural number, unlike the original big-endian destination subfields when reading a marked table. Five numeric fields, each width b: old state at 0, old input head at b, A/B heads at 2b/3b, old output count at 4b. Two dense trit arrays each through cell C: A cell j at 5b+2j, B at 5b+2(C+1)+2j, each width2 with numeric trit 0/1/2. Dense output bit j at 5b+4(C+1)+j, for 0≤j<C. Unused output bits are zero. Total width

    L = 5b+5C+4.

The outer recursion value bound is B (cap by min if necessary). We check that it never clips a genuine snapshot. Since A≥8 and |e|,|y|≤A, C≤(A+2)^2≤4A² and b=2A+4≤3A. Thus L≤15A+20A²+4≤23A²≤(A²+1)^2. The packed natural is strictly below 2^L≤B by the ordinary binary-length bounds. The valid header count q≤raw program length≤A; if header missing/zero use the same dummy q=1 as Z32a. A positive but malformed header/rows keep actual positive count and start rejecting q+1. State≤q+1; genuine work positions/output length at row i≤T are ≤i; input position≤n+1≤C+1. These values fit width b: C+1≤4A²+1 has bit length ≤2|A|+O(1)≤2A+4 for A≥8. These elementary inequalities follow in S¹₂(PV) by the usual length monotonicity and products (or length induction on the explicit power-of-two bound), with all fixed polynomial bounds. No unbounded size parameter is hidden in the recursion.

For any checked Trace and i≤T, Proj decodes the unique one-hot state/head fields of L22 row i by bounded scans, encodes numeric fields at those offsets, copies every work cell through true T as its two-bit trit, fills cells T+1 through C with blank trit zero, copies the exact old output prefix of count ℓ, fills remaining output slots with zero. If L22 ignores unused bits outside checked fields, they are normalized away; raw equality to the original representation is not required. All pack/extract operations are fixed polynomial scans/bit replacements, with guarded bounds above, and yield a canonical packed natural. Bit-by-bit equality through L plus zero high bits implies equality of these numeric packed values in S¹₂(PV) by elementary binary induction. Proj can have a default value on unchecked z or i>T; lemma (1) uses only checked Trace and i≤T.

## 3. Internal parser/width/output agreement, not standard extensional matching

The marker representation is exactly Z32a: raw tape bits low-first, marker following final raw bit. A nonzero marked word has raw length |word|−1. For Good(y), header is 1^n0, with delimiter at bit n, complete F bits at n+j for input position 1≤j≤n, then dense assignment suffix; exact n and F extract by guarded first-zero scan and offsets. Both definitions use these actual bits. The prefix-count invariant says that until the first delimiter the inspected raw bits are all 1, and that after detection its index is fixed. A length-induction scan proves agreement with the original bounded first-one-run predicate. Good rejects missing marker/delimiter/short F and wrong assignment length.

For the original formula parser, L22 tests width multiple of three, legal tokens, the stated boundary/token adjacency, literal unary strokes and signs, exact maximal occurring variable name M (or zero), exact assignment length and at least one agreeing literal per clause. The R606 scanning version has the corresponding prefix invariants: completed clause boundaries and literal token state agree with the actual triple stream, current unary index equals number of strokes since its sign, current maximum is greatest completed literal index, and clause truth flag is OR of already checked agreeing literals in current clause. At literal end update max and clause truth with the actual assignment bit at index name−1; on clause close assert truth and reset. At end require closed grammar and exact answer length. Inducting on the scanned token prefix proves equivalence with the original sharply bounded conjunction of adjacency, index/name and clause-interval tests. Empty conjunction has no literals/clauses and max0; empty clause closes with false truth flag, so rejects. Thus Good_short iff Good **internally**. The same argument applies to the genuine emitted output assignment: convert packed output to its actual length ℓ and ordered prefix bits, not the supplied checking assignment. If a marked word is needed use the original marker at ℓ; no spurious unused zeros count as bits.

For Valid, the actual original program count q is first unary header run, separator then 36q rows. On genuine positive header w=|q+1| and raw length exactly q+1+36q(w+12); check each destination numeric big-endian and each six two-bit action field legal (no 11). R606 scans the same raw offsets over all rows. Inside original L22 Trace the static width certificate contains increment rows 0,...,q+1 with no overflow and top bit of last row 1. Z32a's increment/bit-length induction proves their numeric values and forces supplied width w=|q+1|; dummy q1 only for missing/zero header. Therefore row field equality follows from actual addressed bits and not an independently guessed width. A guarded scan prefix invariant proves R606's validity flag agrees with L22's actual syntax checker; a positive malformed table still uses actual header q and rejects, as in Z32a. All these scans are polynomial bounded by input lengths and explicit row/token indices, implemented by limited notation recursion or sharp Boolean folds. S¹₂(PV) proves their universal agreements by the actual loop invariants; open Boolean implementations of the original sharp tests are precisely the folds already used in Z32a. Conservation gives the same universal comparisons in the fixed PV definitional extension.

This is a proof of the parser schedule as stated, not a claim an independently compiled program with different delimiter/default behavior passes it. The concrete code declarations must implement these invariants and exact tests to obtain (2).

## 4. Row-by-row invariant under notation induction

In S¹₂(PV) fix e,y,z with Good(y)∧Trace(e,y,z). Let T=(n+2)^2 exact actual original deadline and i(u)=min(|u|,T). Use polynomial induction on notation u (parent floor(u/2)) for the open assertion

    Snap(e,y,u)=Proj(e,y,z,i(u)),

including the packed field/capacity invariant from §2. The functions and guards are fixed PV terms; if one states fieldwise agreement by sharply bounded number quantifiers, the actual Boolean folds implement the same open assertion, as in Z32a. Parameters e,y,z are arbitrary, possibly nonstandard. This is a formal bounded induction argument in the expanded arithmetic, not induction on an externally enumerated standard trace.

Base u=0, i=0: both configurations have zero input/work heads, blank arrays and empty unread output. On Valid state0; on invalid state q+1 rejecting, with shared effective q. Original Trace requires exactly this initial row, projection pads unused C capacity blank/zero, and R606 initialization matches. A numeric snapshot equal to zero or containing only rejecting state is within B.

Step u≠0. Parent v=floor(u/2) has |v|=|u|−1. If |v|≥T, original row target remains T and recursion guards skip the update, so equality persists. Otherwise i=|v|<T and by hypothesis packed state agrees with checked old row i.

* If old state is accept q or reject q+1, both R606 and original Trace freeze every field in the next row. This includes work contents and full output prefix, not just state/verdict.
* If live s<q, both select exactly the same input symbol l: 0 at true left sentinel position0, 3 at true right sentinel n+1, or 1+the actual raw F bit at position j (marked y bit n+j as in §3). Both select true current work trits a,b at the decoded numeric heads. With state s, native row index is

      r = ((4s+l)·3+a)·3+b,

  whose bit offset is q+1+r(w+12). Both use the exact original serialized row, common width w, same big-endian destination and six two-bit fields. Valid excludes illegal fields; this computation uses actual bits of e.
* Apply the two genuine writes to the **old** current work cells, preserve every other cell (including all unused capacity beyond T), then update work heads by the prescribed unit move with left clipping at origin0. Input head moves by actual unit action with clipping at 0 and n+1; no new raw bit is read during that row. Update destination state from the row. Before update old heads≤i, so write locations are inside true trace work interval 0..T and packed capacity. Moved heads≤i+1≤T; clipping and numeric encodings agree.
* For append code00 preserve count and output. For code01/10 write bit0/1 at the **old** count ℓ and increment it, retaining every earlier bit; old ℓ≤i<T supplies an available packed output slot since T≤C. Later unused slots remain zero. Native row lookup never reads output. Apply this even if destination is a terminal state: the terminal row's actions are included. The checked Trace next row imposes exactly these writes, heads, state, count and bits; the R606 packed update uses the same field replacements. All next fields fit b, resulting packed value remains <B, so the limited-recursion cap is provably inactive on this update.

At i+1 the canonical Proj packing therefore equals the R606 new state by fieldwise equality and bit extensionality. This also propagates the capacity invariant. Thus (1) follows for all u. In particular the outer notation clock B has length≥T and i(B)=T, giving final snapshot equality with projection of the true checked row T. Note why terminal-at-equality is retained: the induction executes the real update from T−1 to T, including its append/accept, before the guard starts skipping updates. A still-live state at T is not acceptance.

No native time is deducted or added because the *PV streaming computation* uses an outer recursion length O(A^4), not an altered old Q clock. Extra recursion levels after T only copy/freeze. The source machine still has exactly T old update opportunities.

## 5. Conservation and exact original W equivalence

Lemma (1), parser comparisons and final success comparison are universal open theorems of S¹₂(PV) with the fixed named PV functions (or universally closed sharp Boolean tests). Apply the same Buss ∀Σᵇ₁ conservation theorem cited in Z32a and PI-89: these statements descend to bare PV₁ in that fixed definitional extension. This is legitimate only after the actual helper functions have Cobham/limited-recursion definitions and formation/length bounds, not by naming an arbitrary standard function. In particular no general unbounded trace-totality statement in a weak theory was used to justify the induction. Z32a already proves the specific full Trace(e,y,Run(e,y)) universally by its own bounded construction.

In PV₁, instantiate (1) at z=Run(e,y) and u=B using that exact original trace theorem. On Good(y), Short final state and output count/bits coincide with the canonical projection of the actual checked final row T. Thus

    Good(y) → (ShortSucc(e,y) ↔ Succ(e,y,Run(e,y))).

Both require final old state accept q (invalid table cannot pass), and check the same actual emitted ordered bits by the same exact formula/assignment verifier invariant of §3. Good_short iff Good, proven internally, hence for all e,y:

    W_short(e,y)
      ↔ Good_short(y) ∧ ¬ShortSucc(e,y)
      ↔ Good(y) ∧ ¬Succ(e,y,Run(e,y))
      ↔ W_run(e,y).

For malformed/nonverifying y both Good predicates false, so equivalence holds without relying on their irrelevant streaming defaults. Invalid e follows the genuine rejecting initialization/freeze, hence on every Good pair both failure tests true; specifically y=2 empty positive pair witnesses invalid code. If parser defaults are definitionally shared, the stronger all-y row agreement also holds by the same induction. This establishes the requested exact inclusive-clock proof-equivalence as a paper BV/PV argument, **not** merely equality in the standard model. In particular using W_short in the direct-term type is legitimate once this fixed conservative extension is admitted: universal equivalence gives every ground no-witness clause for the same actual term and the original bare provability/nonproof question after definition elimination.

## 6. Remaining authentication blocker (do not hide it)

R606 supplies concrete packed offsets, bounded notation recurrence schedule and native parse/verification primitives; L604/E605 are authenticating finite Cobham definitions. The proof above is a *mathematical* S¹₂(PV) induction/conservation proof for that schedule and matching helpers. It does not yet provide a machine-checked proof object in the actual Jeřábek basis or a complete accepted symbol registry for every parser, bit replace/slice, Step, clock, Proj and output verifier. The exact remaining task is to instantiate those named definitions with checked formation/bound proofs, then attach the row-invariant and conservation derivation (or verified proof translation) to those specific IDs. A formation of one elementary BIT helper alone does not authenticate an entire streaming native predicate or the old W equivalence; a Python simulator test does not discharge the internal universal proof. If the actual submitted helper differs from the row/offset/verification/default invariants here, equivalence is conditional until corrected/proved. Any manifest using W_short should retain paper-derived/conditional provenance until that authentication runs.

This is an endpoint-directed proof bridge, not a new source geometry or the desired P≠NP⇒all genuine finite stages SAT theorem. Even after full verifier authentication the latter remains open. No auxiliary native example added.
