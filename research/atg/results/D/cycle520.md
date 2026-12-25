# D520 · Forced fresh-unit cut cube from one eligible actual reply

Cycle 520, D. Dependencies [D512](cycle512.md), [D504](cycle504.md), [D496](cycle496.md), [D488](cycle488.md), [D480](cycle480.md), [R438](../R/cycle438.md), [Z267](../Z/cycle267.md). Original fixed verified D, unchanged original marked v1 e, all36 rows, true hidden origins, unread append-only output, arbitrary genuine SAT answer, inclusive Q(n)=(n+2)^2. Unlike a requested rectangle of actual D successes, this construction creates a positive tagged product family from **one** eligible actual reply. Testing that family yields either the requested original canonical misses or sufficiently many genuine original successes to refute all models of a precharged C-class weighted-event size. It does not assume the original source admits such a small model.

## 1. Fixed charged tag cube with genuine witness projection

Fix original q, its actual prescribed canonical raw width n', H=Q(n'), and requested k distinct misses. Fix ordinary/precharged C≥1 and an even positive h, to be chosen numerically below. Set K=2^h, charged explicitly before any D query. The desired K canonical words use a product grid of h/2 left and h/2 right forced sign bits, not arbitrary SAT witnesses.

Choose fixed multiples-of-three L*,R*, with N*=L*+R* and n'−N*≥231 divisible by three. Choose the fixed known tail T33^b0 P24^r0 of length n'−N* exactly as D512. It is one fixed suffix label λ=(N*,tail) for the entire cube; no tag-dependent suffix label is needed. Distinctness will come from the fresh unit signs in the normalized base.

For a genuine positive nonempty actual raw F of width n and exact maximum m≤n, split F=A B at the first complete clause close as in D512 (B may be empty). For x∈{0,1}^(h/2), append to A the actual signed unit clauses on names

    m+1, m+3, ..., m+h−1

with signs specifying x (positive unit if bit 1, negative if 0). Denote this left unit word J_L(x). Similarly append to B the signed units J_R(y) on names m+2,m+4,...,m+h specifying y∈{0,1}^(h/2). These are genuine ordinary native clauses; sign changes do not change raw length. For each half append enough fixed name-one tautological residue padding to reach L*,R*, respectively. The resulting canonical candidate is

    G_xy = [ A J_L(x) P_L ][ B J_R(y) P_R ] [ fixed known tail ],

of exact raw width n', with fixed normalized base cut L*. Choose upper input bound U before the call so that

    U + (h/2)(3(U+h)+12) + 231 ≤ min(L*,R*).

Indeed each unary unit on name j has raw length 3j+12, so this inequality gives the residue padding slack for each eligible actual n≤U, irrespective of actual m,split and signs. All widths are multiples of three; use D512's 24/33 taut residue rule. This is a genuine prechecked numerical feasibility guard at the prescribed old n', not a later choice of n' to fit the response.

Every G_xy is positive: take any genuine checking answer a for F (dense length m), and extend by the h forced bits in **numerical name order**, alternating x_1,y_1,x_2,y_2,...,x_(h/2),y_(h/2). All new clauses are units on fresh names or tautologies. The exact required answer length is m+h. Conversely every verifying answer for G_xy must have those h final bits, and its first m bits verify actual F. This is ordinary verifier projection, not a reduced or canonical old-answer assumption: the first m bits may be any genuine satisfying answer chosen by e. The K raw candidates are distinct by signs at their common positions. The whole family is explicitly positive from the one actual genuine F witness, with no unknown positive mixed-word assumption.

## 2. A forced tag cube obstructs small weighted-event models even with holes

Use the D480/D488 C-class time-independent weighted-event model on the normalized base and its fixed suffix λ. A fitting genuine original successful history has ≤2C live crossings of the fixed normalized cut L*: each arrival in a given direction at a fixed coordinate has a distinct class on an on-time halting model run (otherwise the deterministic future repeats until clock expiry). The input label at a virtual suffix entry is always the same λ for this cube. Within a base macro the input stays on its scanned cell until the first nonzero movement or terminal, so there is no unrecorded live cut crossing in its interior.

Suppose a model fits some subset of the original e's actual successful histories among these K candidates. On each such actual history record its ordinary ordered arriving-class cut signature and, at each live cut crossing, the clipped suffix append progress

    z = max(0,min(h,ell−m)),

where ell is its true cumulative original emitted count after the crossing event. In a successful history all output length is exactly m+h. Old elapsed starts/append counters are not assumed part of the model's input; the clipping is solely data of the actual fitted history used to refine the counting. The initial suffix progress is 0 and final progress h. For c observed live crossings there are at most C^c class lists and (h+1)^c clipped progress lists, so across 0≤c≤2C the total refined signature budget is

    A_C(h) = (2C+1)[C(h+1)]^(2C).

This loose upper bound suffices; the D496 falling-factorial palette can only reduce it. Directions are fixed alternating from right first.

Fix one refined signature group. Its clipped progress values determine exactly which **forced final h output positions** were appended on each side of the cut, including a crossing event's own appends on its departing side. Before/after progress partitions these final h positions into at most c+1 possibly empty blocks, one per side visit. The owner of the forced unit of each final output index alternates left/right in numerical order. In any side-visit block of length a, at least floor(a/2) positions have their unit on the opposite side from the event that emitted them. Summing over the ≤c+1 blocks gives at least

    r_L+r_R ≥ (h−c−1)/2 ≥ (h−2C−1)/2

remote forced coordinates, where r_L counts left-owned x bits emitted on the right and r_R counts right-owned y bits emitted on the left. These counts depend only on the refined signature, not on a chosen source assignment.

For any fixed right tag y and this fixed transcript, the entire model's right local visit record lists are the same for every fitted history in the group with that y. Indeed the right raw half and suffix λ coincide, and its incoming class sequence is the same. D496's local deterministic replay gives identical completed aggregate records within each right visit, irrespective of global elapsed offsets. The positions of the remote x bits in these records are also fixed: when a visit crosses the start of the forced suffix, its last z_after emitted bits are precisely the newly emitted final-suffix bits; if z_before>0 then its entire append slice belongs to the final suffix (successful exact final length prevents any overshoot). If no progress occurs, no final suffix bit is emitted. Thus equal clipped progress between visits plus the identical local append strings identifies the exact value of every remote x coordinate, without requiring equality of the possibly varying pre-suffix cumulative output lengths. All observed x with this y in this group must agree on those r_L positions, because every observed old success genuinely verifies its fresh units. There are at most 2^(h/2−r_L) possibilities. Symmetrically for a fixed x there are at most 2^(h/2−r_R) observed y.

These are degree bounds on the **actual partial success set**, not an assertion that all mixed pairs succeed or fit. The group cardinality is at most both 2^(h−r_L) and 2^(h−r_R), hence at most

    2^(h−(r_L+r_R)/2) ≤ 2^(h−(h−2C−1)/4).

Summing refined signature groups proves that any C-class weighted event model can fit at most

    A_C(h) · 2^(h−(h−2C−1)/4)

of these actual verifying canonical histories. No unobserved mix has been replayed or declared successful. This is a source-independent bound on the number of genuine forced-grid successes that can fit a model, obtained from their actual cut observations and forced bits alone. It strengthens D496/D504's conditional acquired rectangle by an explicitly constructed grid of **positive candidate words** and a partial-success counting obstruction; only source successes established by actual replay enter the model-fitting claim.

## 3. Precharge h and number of actual posttests

Choose h even, >2C+1, before the changed query so that the finite integer inequalities

    k ≤ 2^(h−1),
    2^floor((h−2C−1)/4) > 2 A_C(h)

hold. Then the above upper bound is strictly below K/2, where K=2^h. Such h exists with h=O(C log(C+2)+log(k+2)), increasing the fixed coefficient if needed (directly check the two inequalities). For instance the logarithm of A_C(h) is O(C log(C+1)+C log(h+1)); choosing h sufficiently larger than this and log(k+2) works. Treat K as explicitly charged output/test budget, not a free exponential. For fixed C and polynomial k, or D488's precharged growing C=O(log S0/loglog S0) at charged original size S0 with polynomial k, a fixed sufficiently large exponent allows K polynomial in S0. Prechoose the target n' and L*,R* so their numerical slack supports the actual native threshold in §4; if the originally prescribed n' is too small, this construction does not apply. An alternative fixed ordinary padding exponent is legitimate only before the actual normalized q is chosen, as usual.

Posttest all K genuine original canonical candidates at their exact H. If ≥k genuine original failures arise, choose the first k and return the original canonical tuple with the explicitly extended checking answers from §1. Otherwise at most k−1 are failed, so more than K/2 are actual successful original traces. The bound of §2 makes this actual successful partial sample an obstruction to **every** C-class time-independent aggregate event model, independently of the actual success locations. In particular no favorable rectangle of selected D successes is needed: the raw grid is all positive by construction, and the real posttest either supplies enough misses or supplies more genuine successes than any such model can fit. This is a source/model alternative, not a lower bound for arbitrary native e or arbitrary prospective proof.

## 4. Actual changed native query, with exact physical cost

The previous dichotomy applies to an actual raw reply selected by the original fixed D on a prebudgeted changed table. For a meaningful model-directed query, take a chosen C-class weighted-event hypothesis and compile the D512 normalized wrapper adapted to these K forced-unit variants. The actual initial uninterrupted raw sweep computes width n, split s and maximum actual unary name m from its real syntax (finite counters through the prebudgeted U), emits nothing, and performs the width/threshold classification before eligible large setup. Empty conjunction may accept independently, malformed inputs are not positive challenges, and single-clause F has empty B as in D512. The fixed n',L*,R*,h,K,U and threshold are decided before D.

For trial (x,y), the virtual interior pad after A is now the known word J_L(x) P_L, and after B the known word J_R(y) P_R. Precompile two-sided exact finite model summaries for every charged n,s,m,trial,entry side and model class. These simulate the hypothesis's stationary-base event labels on the literal known raw units/pads until a live exit, terminal, undefined row, repeat or old clock overrun; their exact aggregate duration and append word are retained. The old suffix label is one fixed λ after R*, not a variable label depending on actual n or tag sign. At real seam moves hold the physical head on the departing actual cell while its virtual known block is summarized; return to the same side with a stay or move a genuine one adjacent actual cell on opposite exit, as D512. If B empty, summarize the two adjacent known blocks together. Real suffix wall returns use the corresponding physical anchor. Thus arbitrary actual F symbols are physically read, and only a known virtual block is accelerated.

Use the finite-control virtual old elapsed count capped H and exact append counts as D456/D512, with correct terminal equality. The two real tapes are the unary event clock and captured output O. Retain first n+h proposed bits, sufficient for every actual canonical success because m≤n; count the full proposed output even on overflow, and fail nonverifying trials. Macro capture writes take one real update per stored bit. The normalized virtual model has at most C(n+6) compressed event-start configurations (n+1 actual base cells with left sentinel, at most four known pad entries, one suffix entry). Repeat of class+logical coordinate on a proposed on-time halt is impossible, so C physical clock sweeps of n+6 marks include every fitting genuine successful history. Turn/setup and real seam moves are all charged. Capture writes total ≤n+h per trial, not the virtual padded name cost.

To commit a proposed answer, require exact captured length m+h, verify actual F using first m bits by the genuine unary parser (m already counted during complete raw sweep), and check the h last bits against the actual forced sign vector for this trial. All added padding clauses are genuine tautologies and the counted maximum includes the fresh h names. Return/append only the first m actual verified bits to solve raw F, never the added tag bits. This is a real verifying answer for F; no actual source match is inferred solely from W success. Failed trials append nothing; O is cleared over contiguous bits and physical input/clock rewound. All comparison and projection actions are ordinary single-cell finite routines. Threshold n≥T≥h can absorb the extra fixed h-bit check and capture into O((C+1)(n+1)) actual charge per trial. With a fixed explicit overhead constant choose T=O(K(C+1)+h) sufficiently large for the K trials' total charge ≤Q(n); require T≤U before query. The state table extent includes counters bounded by prebudget U,H and trial K, static summaries and source-record lookups, polynomial in charged n',K,C at the stated tag budget. No n'-length actual base scan occurs at runtime.

Thus if any actual original successful canonical G_xy history fits the proposed aggregate model, W would succeed on raw F at its own exact Q(n) with its projected genuine witness. The model may independently produce another genuine projected verifying answer, which is harmless for miss-based acquisition. This extends D512's one-way mapping to fresh forced units with a different output length, not a claim of preserved identical native outputs after projection.

## 5. Actual fixed-D consequence and limits

Submit the actual compiled W on the same original seed/context to the unchanged verified D. An honest F-seed decision is retained; a genuine returned wrapper miss outside the predeclared interval remains a width escape. Empty input and other short residual paths may use previously charged mechanisms, not a presumed favorable D distribution. For an eligible genuine positive miss F, its supplied checking answer gives explicit genuine verifying assignments for **all K** actual prescribed-width targets in §1. At the full TV0/PV1 endpoint run the standard charged actual canonical posttests (or use independently supplied real complete traces). The dichotomy of §3 gives either k original canonical positive failure traces or a concrete greater-than-K/2 collection of genuine original successful histories refuting every C-class model via the forced-cut counting certificate. They share the original fixed n', cut L*, fixed suffix label and actual raw grid coordinates even if earlier D replies had different length. We do not need to invoke D again or find a particular favorable mixed word. In L2 take k=1; the k-case uses the requested actual normalized k target only, not an inferred Batch consequence.

This is a productive actual selected-source acquisition alternative: if a separate proof-specific source theorem guaranteed a fitting small C model for these eligible genuine successes, the rank/traffic/model-obstruction branch would be impossible. No such theorem is asserted for arbitrary e or prospective PV1 proofs. Complete failure traces are supplied by original actual posttesting, not by unmatched hypothesis output or an inferred missing trace; no blanket weak V0 trace totality. All real costs and width positivity are explicit. Neither principal independence implication follows from this source-specific obstruction alone.

Finite control [forced520.py](../../experiments/forced520.py) constructs all 16 genuinely positive width900 targets of a small h=4 cube with fixed cut300, exact fresh maximum five and all four forced sign bits. An actual serialized native source emits the base and one fresh bit before the cut and the remaining bits at the true right wall; its actual successful histories satisfy the clipped-suffix ownership and remote-bit degree constraints in four genuine state-signature groups. It also checks integer palette inequalities for several charged larger C,k examples without generating their huge target cubes. This is finite source/counting validation, not an execution of original D on a satisfying large-budget family or serialization of the entire K-trial wrapper.
