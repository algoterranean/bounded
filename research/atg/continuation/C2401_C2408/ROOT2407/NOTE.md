# ROOT2407 — Exact classification in a true-feasible expansion

## Main result (mathematical theorem at the explicit canonical-hull interfaces)

Let C be one of the uniform decision classes TC⁰, NC¹, L, NL. Write FC for its bit-graph function class with ordinary two-sorted polynomial output bounds (uniformity is essential). Let T_C be the named Cook–Nguyen theory in the canonical old language with its actual axiom witnesses. Let U_C include the universally true quantifier-free sentences of its countable feasible-function language, plus the true universal closures of bounded-number matrices in that language. Each bounded-number matrix may quantify only number-sort variables, not strings. Use the canonical expansion with symbols for fixed FC functions, not a single uniform evaluator for all symbols. Assume the explicit axiom witness and closure interfaces in the named theory analyses of this loop. Put W_C = T_C + U_C.

Let D be the old conventional native deterministic SAT total-decision sentence (one fixed legal code and positive internal degree, actual clocked first-terminal record, YES iff a represented satisfying assignment exists). The following classification does not identify W_C with bare T_C:

1. **W_C proves D iff SAT belongs to C.**
2. If B is any premise supplying the original full-FP-closed D-positive model (in particular PCM/IO-US, or the ESNL sufficient criterion of G2396 with its controller interfaces), then **under B, D is independent of W_C iff SAT does not belong to C**.
3. Under B and SAT not in C, D is also independent of every included named bare T_C retaining D. We do not claim the converse for a bare named theory.

In particular, for each named theory, in the P=NP world the test for independence in W_C is exactly the corresponding **uniform** strictness C ⊊ P. In the P≠NP world, SAT not in C is automatic and the original B supplies the positive model. No separation TC⁰ ≠ P, NC¹ ≠ P, L ≠ P, NL ≠ P, or relation forcing such a separation from P≠NP is assumed proved.

### Proof, conditional negative model case

If P≠NP, the standard expanded model of W_C refutes D by its native standard correctness theorem. Otherwise P=NP, and SAT not in C implies P not contained in C. Take a fixed language L0∈P\C and an actual uniformly polynomially bounded deterministic native computation deciding L0; if desired choose a tally-free binary input language with polynomial native histories. A complete correctly encoded history permits extraction of the final decision bit by bounded comprehension and bounded numerical operations. The actual time bound may be padded to a fixed polynomial T(n) using absorbing terminal states or a bounded terminal marker; every partial history has an actual next row, and initial history and one-row extension are bounded definable.

Suppose a finite list of FC terms with finitely many numeric parameters each bounded by T(|x|) covers the complete history for every standard x. Enumerate all numeric tuples and all listed terms in parallel (fixed powers of input size, fixed finite list, not an input-dependent class index). The standard history verifier is bounded-number/bit local and hence uniform AC⁰ after choosing the ordinary fixed rectangular coding; check each candidate, choose the first valid index by bounded search, and read the unique output bit. FC term composition and polynomial parallel enumeration/selection belong to C (including NL: use NL=coNL and closure under bounded / polynomially many index conjunctions and disjunctions). Thus L0∈C, contradiction. Therefore for every finite list there is a standard input simultaneously avoiding every candidate and every allowed numeric tuple.

Apply ROOT2383 with the countable FC-term language and named axiom witnesses. In the finite diagram built from standard structures, fresh numeric appointments are chosen by the ambient bit-boundary fact; finite avoidance holds uniformly over all their values. Include true universal-open and true universally bounded-number formula requirements. The canonical term hull inherits the axiom witnesses (actual FC functions), and bounded-number formula absoluteness follows by FC bounded search/witness selection. In the hull, the appointed ambient terminal verdicts contradict candidate D via represented initial, omitted full history, and one-step extension. Thus W_C has a D-negative model. This does not require the ambient SAT truth to coincide with represented SAT, nor any efficient way to find the appointment.

This establishes W_C does not prove D whenever SAT∉C, regardless of P vs NP truth.

### Positive-provability case (why the augmented-theory boundary is sharp)

Suppose SAT∈C. Since C⊆P, P=NP. Standard fixed-machine Cook–Levin compilation of a P decision language uses a fixed uniformly bounded tableau and local checks; its marked raw CNF can be formed by uniform bounded comprehension (historical padded address compiler). Hence P⊆C by closure under composition, and C=P. The same argument for polynomial-output functions via bit-graph decision and length shows FC is ordinary two-sorted FP. This is equality of semantic function classes, not equality of bare bounded theories.

Pick one fixed standard polynomial-time native deterministic SAT solver E with fixed standard exponent d, a genuine polynomial-time full-history and clock producer Rec(F), and the polynomial-time satisfying-witness routine Wit(F) (ordinary SAT search self-reduction). Pay the entire full history in its polynomial output bound. It is important that Rec does not use any unrepresented witness and that E,d are constants, selected before F. The native standard correctness identities are all universally true bounded-number matrices over E,d, Rec and Wit:

* Rec(F) is genuine accepted first-terminal evidence, its positive sign implies Val(F,Wit(F)).
* For any proposed witness w with Val(F,w), Rec(F) has positive sign.
* Native degree, legality, malformed-input guard, and actual clock/packed history validity hold on the corresponding input guards.

All needed string functions and numeric projections belong to FC because C=P; hence these identities are axioms of U_C. Using the named function terms as record and positive witness existential witnesses, and the universal challenge identity for the converse, gives a first-order derivation of D in W_C. The old-language D is retained as the same sentence. No global assertion that every true existential string formula belongs to U_C is used. This provides an actual positive proof after selecting standard E,d and their feasible routines, not a proof in bare T_C and not a claim the identities are independently proved in that bare theory.

Together the two cases prove (1). Under B, the actual FP-closed positive model restricts to this FC language and W_C, as in G2388; hence W_C cannot prove ¬D. Combine with (1), giving (2); both models restrict to every included bare T_C, giving (3). All axioms of W_C are standard true; it is not asserted effectively axiomatizable.

### Exact conditional applications

For each individual C:
- PCM (or IO-US) + SAT∉C implies independence of ordinary D in T_C and the indicated true-feasible extension.
- P=NP + C⊊P alone implies independence in T_C and W_C: the standard model supplies positive truth and the omitted-trace hull supplies negative truth. This statement is logically possible but its strictness premise remains open for these classes.
- Under P=NP + C=P, W_C proves D, so an unconditional result that W_C never proves D would separate C from P in that world. It would be incorrect to generalize this obstruction to bare T_C, whose finite axiom system need not contain the solver correctness identities.
- Under P≠NP, PCM/IO-US still supplies stronger endpoint independence; this new theorem adds the case-neutral uniform condition and an exact boundary in the true-feasible extension, rather than extending above PV₁.

The ROOT2383 representation-invariant extension applies simultaneously to natural alternate fixed D_i with the genuine bounded prefix-query maps and upward-absolute deterministic terminal verifier. The positive-provability argument holds for each D_i with polynomially balanced NP-complete verifier and actual ordinary fixed native solver/receipt/YES-witness producers under C=P. This is an external schema, not quantification over arbitrary standard-equivalent arithmetic formulas. For the specific clique and 3-colorability encodings see R2393/D2394. For other NP-complete verifiers the positive side can use Z2395, while negative class-hull transport needs the separately established prefix map.

## Verification scope
The accompanying Lean Std file checks the logical classification assembly, with the standard-case, omission-case and constructive-positive interfaces explicit. It is not a Lean construction of the actual countable model, a proof of an open complexity separation, or a new complete source replay. The external proofs use ROOT2383, the archived native D checker (G2388), and the separately audited named-theory closure interfaces. No public push.

## Sharper old-language form and simultaneous criterion

L2405 independently identified the old-language strengthening. Write W_C^old = T_C + U_old^b, where U_old^b is the set of all universally true old-language bounded-number matrices (no new FC symbols). The exact classification also holds for W_C^old provided the standard Cook–Nguyen characterization of FC by Σ¹_B-definable, provably total functions in T_C is used. In the SAT∈C case, each fixed paid record/witness producer has an old-language graph of the form ∃z δ(F,r,w,z) with δ bounded-number, standard graph correctness, and totality provable in T_C. Use joint output coding or a fixed finite tuple of total graph definitions. The universally closed implications from δ to actual record validity and positive/negative witness correctness belong to U_old^b, so existential elimination and introduction give D. This does not require new function symbols in W_C^old. The same old-language negative hull proves the converse; the PCM positive model already preserves U_old^b (G2388).

Because the named uniform classes satisfy TC⁰ ⊆ NC¹ ⊆ L ⊆ NL ⊆ P and the fixed bounded Cook–Levin compiler is available, SAT∉C iff NP≠C. Thus under B and NP≠NL, the same theorem yields independence in **all four** named theories with their true old bounded-number extensions, and independently in each bare theory. This simultaneous sufficient assumption is considerably more familiar than a claim that P≠NP forces P≠NL; it permits the P=NP but P≠NL case, although it is not a proof B follows from NP≠NL. For any individual true-bounded augmented T_C, removing even the NP≠C condition from a PCM-only theorem would imply NP≠C unconditionally: if NP=C then P=NP, original IO-US (hence PCM) follows from a fixed polynomial SAT witness search, yet W_C^old proves D by the graph argument. The corresponding bare-theory statement does not follow from this reasoning.
