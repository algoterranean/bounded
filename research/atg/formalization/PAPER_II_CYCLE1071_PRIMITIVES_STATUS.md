# Paper II cycle 1071 — actual binary primitive closure

Owner verified pinned Lean 4.26.0. Four new modules, 20 printed theorem axiom sets; standard axioms only, no sorryAx. Actual finite CN formation constructors, not opaque operations.

* PaperIIBinaryCNBase1071: canonical LSB bit argument representation and exact decoded argument; all canonical arguments are represented. Rep requires exact pointwise equality of actual output bits.
* PaperIIBinaryCNAddArithmetic1071: carry into bit i iff some generated lower bit pair propagates by at least one input bit at each intervening position; exact carry recurrence and actual sum shift and bit law.
* PaperIIBinaryCNPrimitives1071: zero, add, smash actual formed bounded comprehension. Add's carry is a bounded formula over bit positions, not an oracle. Smash yields exactly the single bit at product of the two bit lengths.
* PaperIIBinaryCNSuccLenMsp1071: successor via actual addition with constant canonical 1; unary numeric magnitude converted to canonical binary by actual bounded CN recursion with verified cap and no truncation loss. Length converts literal string length; msp searches only unary j≤input bit length and equates its actual canonical binary representation to shift parameter, then reads i+j. Exact for arbitrary binary shift, including huge values whose output is zero.

These six primitive functions supply the pointwise compilation condition used by the source model closure proof; multiplication and notation recursion are separately owned by search758, and composition and whole coordinate integration are separately owned by root. No assertion of full binary PV closure from these primitives alone.

Frozen hashes:
e179f3c4d2e18a010bc8034dbd46e6ace68c302b5dd4919b3d97fa9074e23dc4  PaperIIBinaryCNBase1071.lean
51578be88f9bec58e82ada80ee5064910ea7b4bbef118af0401dc6ad440431b2  PaperIIBinaryCNAddArithmetic1071.lean
b8d27a82bcc24987e709b36bb43a6372caf1ffccd98734cc312b386259027d97  PaperIIBinaryCNPrimitives1071.lean
d5bd47ae65fd9ca2ee991f5517825782ca4bdd16a67a27d42db6fa4cb366be91  PaperIIBinaryCNSuccLenMsp1071.lean

Additional completed module PaperIIBinaryCNMul1071 (7 theorem axiom prints). Actual formed Horner scan on high bits of multiplier, limited recursion on its literal bit length. Partial accumulator at stage i equals a*(b div 2^(|b|-i)); exact bit recurrence, all intermediate partial products at most a*b, cap |a|+|b| never discards a required bit. Exact mul_rep. Thus all seven binary primitives done (27 prints across five modules), only notation recursion is separately assigned.
4acb917319a2c807f8be644e2b770e4d34c5f07e01f19ce1c3ab3336c8c539e3  PaperIIBinaryCNMul1071.lean
