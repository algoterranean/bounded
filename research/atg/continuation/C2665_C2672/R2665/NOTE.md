# R2665 — internal variable-size shared arithmetic DAG support, paid scan

## Scope and strategy

R2657 verified literal object-PV₁ support identities for every externally fixed finite expression over represented nonnegative numeric terms. This role attacks uniform variable-size shared DAG compilation inside the exact original Oliveira candidate's word/VPV model, not another ordinary finite tree proof.

The source pin is 9dcae6190db06a0a02c00733ce833d3fbb44f746, independently checked in R2649/X2656. Actual Fold/History/Append modules implement the candidate's topological circuit scan. Net holds internal gate count H, multiplication/AND flag, left/right wiring matrices. A wire selects its first indicated *earlier* gate, or its own local source row if no earlier gate is selected. The output uses the extra left row H. Gates can share all earlier values. We reuse the exact wiring semantics Wire.relate, not a new inductive external list of gates.

### Arithmetic scan and the clipping issue

For arbitrary **internal** width v>0 and actual arithmetic source banks X,Y of v-bit rows, interpret each row by its binary-word length as a nonnegative model number (a unary marker representation of the value, not its binary numeric magnitude). Define actual VPV arithOps on two source strings: Partial.ones of length len(X)+len(Y) for false tag, len(X)·len(Y) for true. Fold.run constructs a real represented table with H rows and width v by History.run, clipping each changed row at v via existing Register.get. Thus this is genuinely a paid bounded arithmetic evaluator, even when unrestricted ordinary numeric values would explode under repeated squaring.

For every model, if W is the operation's all-ones marker of length a, Register.get v W has bit i iff i<v and i<a. At positive v, the clipped word has nonzero length iff a≠0. Forward: if a=0, every bit is false, so the clipped length is zero by leFromBits. Reverse: if both a,v are nonzero, bit0 is set, implying nonzero length by actual word axiom. Numeric add_support and mul_support, derived from nonnegative order, turn this into OR/AND of row-length supports.

This is deliberate: clipping can invalidate numeric equality but cannot turn a nonzero sum/product of two nonnegative naturals into zero at any positive cap. It preserves Boolean support; it is not a free representation of all unrestricted huge intermediate arithmetic values. For exact numeric semantics at a gate, check opVal of actual predecessor values ≤v and apply Fold.exact_row, then Partial.length_ones. If all such local caps hold, every row obeys exact numeric recurrence with original sources; if any clipping has occurred, later local correctness need not restore unrestricted original numeric result. This matters for claims involving heights/coefficients rather than support.

### Uniform shared scan proof

Let S=actual Signal.run Boolean circuit table and T=actual Fold.run arithmetic table over the *same* Net and respectively one-bit and v-bit source banks. Assume pointwise source support agreement initially. At any internal gate i, if all earlier row pairs agree in support, the actual Wire.relate transfers the equality to corresponding left and right ports (whether first earlier gate or local source). The actual Fold row equation and Signal Boolean equation, combined with clipping support, give support equality at row i.

To apply induction with nonstandard H, the property is not a meta-level arbitrary predicate: open_relation explicitly builds a candidate OpenFormula on index i, paid width and two represented tables, testing bit(row S 1 i,0) iff len(row T v i)≠0. The actual archived strong bounded induction lemma applies to this Definable open property for internal H. all_rows and out_support therefore address every internal row, and the extra output port follows by the same wire relation. Unlike an external List proof, this uses actual represented scans and an actual internal induction scheme.

No independent source-support premise is needed after building flagsTerm from each literal numeric source bank: Mark.flags computes one bit per source row, indicating length nonzero. It covers H+1 left/output and H right rows. Projection realizes exact source relation using the bit of the one-cell row. projected_output compares the literal projected Boolean board to the clipped arithmetic board in one model, for any raw wiring matrices (including repeated pointers, forward pointers ignored by the common semantics).

### Literal first-order target

ObjectSupport2665.lean packages the uniform result into seven actual object words: height marker, width marker, operation tags, left/right wiring and left/right numeric banks. Both actual internal scans are terms formed through archived Fold.term and Signal.term, and outputs through Wire.portTerm. The compiled first-order sentence is the universal closure of the open property

    width ≠ 0 → (len(arithmetic-output) ≠ 0 ↔ support-bit(Boolean-output)).

The graph is only relevant to a later suitably bound source injection. Here the source banks can be arbitrary values. The exact candidate's atom, close, Erase.strings, atom_iff, reduct, completeness and finish give literal Bound if successfully compiled, containing Proves PV₁ and finite Fragment support; not an unverified external Lean property.

### What a subsequent lower-bound application still requires

A nonnegative arithmetic/tensor contraction with inputs encoded by a legitimate monotone Boolean graph-bit source must first be paid as a scalar shared DAG of this syntax, with each local numeric source support exactly that of an edge input or fixed Boolean constant. Arbitrary opaque source calculations, signed values, cancellation/modular zero divisors, rank factorizations, or free access to exponential tensor coordinates are not allowed. The theorem only supports the same zero/nonzero function after arithmetic source projection, not equality of numerical outputs, ordinary arithmetic bit complexity for unbounded height, or magic support compression. One can then apply the original bound on the corresponding binary monotone DAG, after charging its rows and source descriptions; the uniform compilation from arbitrary contraction syntax and exact natural graph readback is separate. No new general circuit lower bound or P-vs-NP independence asserted.

## Controls

controls.py tests the common first-earlier-reference wire semantics on arbitrary raw pointers, true/false output pin and direct sources, shared rows, clipping and exact numeric recurrence, against an independent unrestricted finite evaluation. It includes an explicit repeated-squaring fixture with growing magnitude. Fresh checks: 257 DAGs, 2580 rows, 1039 local cap successes, 1541 clipped rows, 39 globally paid cases, full/capped/Boolean support always agrees. This is a finite control, not proof that nonstandard internal syntax compiles.

## Kernel and restoration status

The candidate was cold-restored with its unchanged exact source pin and all eleven dependency commits (provenance.log). The original candidate complete build archive is present in the restored checkout. Mathlib pinned official-cache archive initially hit a /tmp capacity limit during overlapping extraction; obsolete copies removed and the single verified cache restored into workspace disk. The new two source modules are a proposed verification target until a clean exit and explicit axiom inspection are recorded. No new Lean declarations counted from source-only proof sketches.
