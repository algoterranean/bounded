# E32 · Three v1 tables and a restriction to formula evaluation

E, revision 1. Analytical proofs submitted to PI, L and X for review. The [contract](../../baseline/Track_A/WORK_ORDERS.md), [v1](../../Geometry_and_Independence.tex) and [L22 tableaux](../L/cycle22.md) apply throughout. No separation or soundness assumption enters either internal proof. The grants are engineered restrictions of trace totality. Neither grant promises a winning challenge or any reply from a hypothetical SAT solver.

## E32a · H32-PAR

Let PTr be ∀X ∀x ∀Y (Enc(x,X,Y) → ∃Z Trace(ē,Y,Z,(24x+2)²)), where ē is the marked constant parity table below. Let Par be ∀X ∃P [¬P(0) ∧ ∀i<|X| (P(i+1) ↔ (P(i) XOR X(i)))]. Then

    V⁰ ⊢ PTr ↔ Par,     V⁰ + PTr = V⁰(2).

Equality concerns the common original language. See [Nguyen §3.3, Definition 3.20 and (3.20)](https://www.cs.toronto.edu/~pnguyen/studies/thesis.pdf#page=47). The negation of the internal equivalence claim is failure to derive at least one implication, witnessed semantically by a V⁰ model satisfying exactly one sentence. A mismatch on even one scan or framing convention could invalidate the construction.

**Graph.** Use [Z28c](../Z/cycle28.md)'s words

    C₀ = 000010100101011100101001
    C₁ = 000011100101010100101001

and n=24x, A=1 if x>0 and 0 otherwise, T=(n+2)². Enc requires |Y|=2n+2+A. For offsets below this length require ones exactly on

* indices below n,
* indices n+1+24i+r with i<x, r<24 and the r-th zero-based bit of C indexed by X(i) equal to one,
* index 2n+1 when A=1,
* index 2n+1+A, the marker.

The delimiter at n is zero. Outside X use zero, as guaranteed by the string axioms. These tests use number bounds and finitely many constant bit tests. Comprehension gives the unique marked pair. L22's token checks reduce to the eight tokens in a block and close-to-open adjacency. Each block has opposite signs on variable 1. The chosen answer is 1 on nonempty words. At x=0 the marked pair is 01, the empty conjunction with empty answer. Thus Good follows in V⁰. The input tape sees only n formula bits.

**Table.** With scan (s,c,a,b) in lexicographic order, c ranges over left sentinel, zero, one, right sentinel numbered 0 to 3. The work scan alphabet is blank, zero, one numbered 0 to 2. Row number 36s+9c+3a+b writes back a,b, keeps both work heads still and emits nothing. The fields after destination are thus a,b,D,1,1,0 with each two bits. Use D=2 on advancing rows, D=1 elsewhere. State 0 on c=0 advances to state 1. State 1+24p+r, 0≤r<24, p∈{0,1}, on c=1,2 advances to

    1 + 24 (p XOR [r=5 and c=2]) + ((r+1) mod 24).

Every other row rejects stationary into state 50. There are q=49 nonhalting states, accept 49 unused, 1764 rows, six destination bits and m=50+1764·18=31802 native bits. The marker adds one logical bit. The fixed static certificate has six-bit binary rows 0 through 50. The checked increment and final leading one force these data for any trace by finite cases on width ≤51. No variable-width binary conversion is invoked.

**Trace to array.** With Z as parameter, bounded induction on i≤x gives at time 1+24i the input position 1+24i, a state 1+24p for a unique bit p, stationary work heads at zero, blank work and zero output length. The first transition establishes the base even when the right sentinel is adjacent. For i<x unroll 24 transitions. Exactly transition 6 of this block tests the data bit and the next checkpoint has p XOR X(i). The last checkpoint has input position n+1 and still precedes rejection at n+2. Comprehend P(i) for i≤x by testing state 25 at that checkpoint. This gives the recurrence through x. Taking x=|X| proves Par. No induction assumes existence of an array.

**Array to trace.** Given P from Par, abbreviate p(i)=P(min(i,|X|)). Its recurrence holds through x by cases at |X|, including |X|=0. Do not presume values of P beyond its guaranteed range. At t=0 use the initial configuration. For t=1+24i+r with i<x, 0≤r<24, the input position is t and the state is

    1 + 24 (p(i) XOR [r≥6 and X(i)]) + r.

At t=n+1 use input position n+1 and state 1+24p(x). From n+2 through T use state 50 at that same position. Work heads and output length are always zero, cells blank through T and unused output bits zero. Use one-hot indicators for the designated values, the constant width data and L22's fixed paired offsets with zero padding. Bounded comprehension suffices for all fields. The formula for (i,r) uses bounded search in the displayed ranges, with uniqueness and coverage by induction on consecutive blocks. Across r=5 the update performs the indicated XOR. Across r=23 the recurrence identifies the next state. All other data transitions simply advance. The right sentinel rejects stationary, and every subsequent configuration is frozen. At x=0 the states through the inclusive deadline are 0,1,50,50,50. This proves PTr.

**Counter cross-check.** In the same template replace the parity states by 1+r and advance work head A exactly on the toggle test. The default is stationary reject 26. This is the [Z28c](../Z/cycle28.md) counter, q=25, 900 rows, width 5, m=15326. The position at r is the count before the block plus [r≥6 and X(i)]. Its reduction modulo two agrees with p at every data instant after accounting for the current toggle. Movement is at most x cells. The parity proof never takes this counting array for granted.

## E32b · A VNC¹ grant using the same interpreter as Z28d

Take MFV as in [Nguyen §3.4, (3.22) and Definition 3.21](https://www.cs.toronto.edu/~pnguyen/studies/thesis.pdf#page=48). For each a,G,I an evaluation Y has leaves Y(a+j)=I(j) for j<a and nodes 0<i<a equal to the AND if G(i), OR otherwise, of nodes 2i,2i+1. Index zero is free. Let HTr assert for every a,G,I and every marked pair satisfying the schedule graph below, existence of a full L22 trace for the one interpreter specified here. Then

    V⁰ ⊢ HTr ↔ MFV,     V⁰ + HTr = VNC¹.

Negation again means a V⁰ model satisfying exactly one of these grants. Arbitrary instruction streams are excluded by the schedule graph. This restriction is essential to the reverse proof.

**Serialization.** Implement [Z28d](../Z/cycle28.md) opcodes 0–9 with one command per 96 input bits, taking the four data bits in high-to-low order. Use state 0 and then consecutive lexicographically ordered tuples (f,m,h,r,v) for source flag, AND mode, accumulator, offset 0≤r<96 and prefix value 0≤v<2^⌊(r+18)/24⌋. There are 8(6+48+96+192+288)=5040 tuples. Initial entry and sentinel/default rules are as in E32a, with reject q+1. At data offsets 5,29,53,77 append the input bit to v. At offset 95 execute the opcode, reset r,v to zero and advance. Every data offset below 95 advances r and preserves work and the three flags. The prefix v persists except at the four append offsets and the reset. Codes 10–15 reject while advancing. Copy scanned symbols unless writing a bit, use work symbol 1+b for bit b, treat a blank read as false and start with A as source. The exact physical actions appear in [interpreter](cycle32.py). Thus q=5041, width 13, 181476 rows and 4541942 native bits. Validity and the one-command update are finite case checks on fixed constants in V⁰.

**Schedule.** Set g=2a, d=max(a−1,0), B=2g+2, H=gB+g+1, N=2g+dH, n=96N. Use the preceding marked graph on 4N blocks. Load g entries, first a zeros then a leaves, and issue g BackS. In layer z<d install only gate p=a−1−z. For each u<g in increasing order issue Begin, g Reads, g BackS and Put. At u=p use mode G(p) and select just 2p,2p+1. Else use OR and select only u. End the layer with g BackD and Swap. The gate starts at command offset 2g+zH+uB. These fixed arithmetic offsets, tests and constant opcode digits give the bounded graph directly from a,G,I. No tree addressing by variable powers is needed. Empty a gives no commands and a=1 gives only initialization.

**Extraction.** At 1+96(2g+zH), z≤d, read the g source entries indicated by the flag. Initialization returns both heads to zero. Within a gate, after l reads the source head is at l and the accumulator is the AND or OR of selected cells below l, with the identity on the empty set. Bounded induction using the trace proves this, the rewind, the write to u and the unchanged source. After g gates the destination rewind and swap therefore give a row changed only at p. Positions above p persist across all later layers. In particular its children already have their final values at installation. This follows by bounded induction on subsequent layer indices for each fixed position. Comprehension of the final source row thus gives MFV, since leaves were loaded unchanged and each positive internal index is installed exactly once. For a=0 take the empty string.

**Reverse including intermediate states.** Given MFV's Y, the source at layer checkpoint z is the g-bit row

    R(z,u) = [u≥a−z] AND Y(u),    u<g.

Uninstalled entries are written zeros. For a>0 index 0 remains zero. The scheduled update of R(z) is R(z+1) by the two children equation and all single-input copies. The flag is z mod 2, computed by bounded division of a number by a constant. Before the first layer the destination is blank. At z>0 it holds R(z−1). To define every command boundary by comprehension use the following rules.

* During the initial loads only the loaded prefix of R(0) is present, with source position its length. The backs reduce that position by one each. The destination stays at zero and the flags stay zero.
* During gate u the destination cells below u are R(z+1), the rest retain the old destination, and its head is at u until Put. The source is R(z). After l reads use position l and the bounded universal or existential fold above. During the g backs use position g minus the number completed and retain the full fold. Put advances the destination and leaves the control bits unchanged.
* Before Begin, use the previous gate's mode and result R(z+1,u−1) if u>0. At u=0 use initial zeros for z=0, else the previous layer's last mode and result R(z,g−1). After all gates retain the last mode and result during BackD and Swap. BackD moves from g down to zero. Swap toggles only the flag. These rules agree at successive layer checkpoints, including the final checkpoint. Outside the work range all cells are blank.
* Within a command use that boundary configuration with r processed bits, the corresponding at most four-bit prefix v from the input, and input position equal to time. The action takes effect only at the next boundary. Include initial state 0, rejection at n+2 retaining work and input position n+1, blank output, fixed static data and frozen fields through T.

All cases have bounded number tests on supplied parameters. Substitution checks adjacent boundaries and each interior transition, so comprehension gives HTr without assuming a long recursion sequence. This identifies the theory for this specific restricted family. It gives no strictness between adjacent theories.

## Costs, checks and scope

All three programs are public constants. Encoded input construction uses only supplied parameters. The native run has n+1 right moves, n+2 transitions, no output, no advice, selector, resets or preprocessing. The interpreter uses work positions 0 through g. Logical traces extend through T=(n+2)² and have polynomially many paired positions. No aggregate cost or selector inference is made. These rejecting machines admit the empty witnessed failure, and arbitrary successful outputs on other machines remain permitted. No conclusion follows here on either proof polarity of L⁺, M_f or L⁻, or on NoRef₂.

Run `python3 -B results/E/cycle32.py` from atg with Python 3.10+ and assertions enabled. Expected output is `E32 checked 511 parity and counter words and 43 heap evaluations`. The [control](cycle32.py) round-trips every scan row with the [original serializer and parser](../../baseline/Track_A/checks.py), replays decoded rows through halt and compares baseline runs for all words through three blocks and one heap at each a≤3. It checks every live parity and counter phase through eight blocks, separately tests all finite sets of length ≤5 at x=0,…,7, and compares the checkpoint rows for all heap instances through a=3. It does not materialize the frozen quadratic tail or mechanically check the internal proofs.

Review the final checkpoint, constant-width certificates, carryover of the two flags across Swap and the untouched part of the destination tape. A next test is whether restricting a single program to a one-way scan with *stationary* work heads can still realize MFV over V⁰. The counter and interpreter here do move their work heads.
