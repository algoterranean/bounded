# D2138 — Global object-PV soundness of the unchanged packed proof and exact goal checker

**Result.** The complete original G2036 packed proof receipt is now proved sound for arbitrary assignments satisfying its entire explicit base array, by genuine open polynomial induction and the already verified actual source row rules. Any numeric row index strictly below the original proof clock length is certified satisfied. The original independent goal receipt at any paid query prefix now certifies its exact requested clause satisfied. These are finite formal derivations in the archived printed calculus, not merely semantic evaluation theorems. No ordinary-PV independence theorem follows yet.

## Statement and proof

Write (P(c,w,b,bc,r,k)) for the unchanged original proofCode and (G(gc,w,r,c,g)) for the unchanged original goalCode. Here (c) and (bc) are original paid carriers for the proof and base arrays, (w) supplies actual packed field width, (b,r,g) are literal packed base/row/goal words and (k) is the literal cap. Let (S(C,A)) denote the original satCode. D2130's convenience Boolean conjunction scanners are retained verbatim: (B(bc,w,b,A)) checks every represented base mask and (R(q,w,r,A)) checks every represented proof-row mask through paid carrier (q). Neither changes the original receipt checker.

The main invariant is the actual open formula
$$
 (|q|\le |c|\;\land\;P(c,w,b,bc,r,k)=1\;\land\;B(bc,w,b,A)=1)
 \implies R(q,w,r,A)=1.
$$
Its object derivation holds under the literal source proof system, not just in standard natural numbers.

- **flagAdvance4 / flagAdvance_at** provide the precise forward recurrence of the helper scanner at the actual half (p=\lfloor q/2\rfloor) for (q\ne0): if the prior aggregate and the current flag at (|p|) both pass, the aggregate at (q) passes. This is proved by actual even/odd notation recurrence with object Boolean bound and equality substitutivity; not by assuming evaluator semantics. The existing D2130 backward extraction is specialized to arbitrary numeric indices by flagAll_at. Neither direction imposes a representability or cut-closure assumption on the numeric queried index.
- **rowAt_source** is the exact arbitrary-term specialization of D2130's actual archived rowAssignment_source, using proved substitution identities. The original full proof clock remains fixed; a current paid query (p) only determines the row index (|p|). Input references and both earlier parent references are literal old packed fields.
- **global_half** closes the induction step: if (q=0), aggregate one follows from the original helper's notation base, otherwise (|q|=|p|+1) gives (|p|<|c|). The IH yields the full earlier-row aggregate at (p), and the numeric-index extraction provides all three conditional earlier/base satisfactions required by the D2130 local rule. That actual rule uses the original accepted input/weakening/resolution disjunction, including its literal masks/pivots/clocks. It yields satisfaction of the current exact row; the forward recurrence extends the aggregate to (q).
- **global_paid / archived_global_paid** apply the actual Ax.induction open PIND to the invariant and the actual D2106 historical finite-derivation translator. Its closed result belongs to the exact archived PrintedProvable predicate, including the printed ordinary sharply bounded induction assumptions used earlier in local arithmetic. No new object axioms or external semantic truth rule appear.
- **fullRowSound_source / archived_fullRowSound** instantiate (q=c) then extract **arbitrary numerical index** (i<|c|). Under original (P=1) and base satisfaction (B=1),
  $$
  S(\operatorname{rowField}(w,r,i,0),A)=1.
  $$
- **goalSound_source / archived_goalSound** preserve independent goal carrier (gc), paid query (p) with (|p|<|gc|), and the original proof carrier (c). The literal goal fields are (j=2|p|), (i=\operatorname{slice}(w,g,j)), and (v=\operatorname{slice}(w,g,j+1)). Original (G=1) supplies both (i<|c|) and the primitive equality (v=\operatorname{rowField}(w,r,i,0)) via actual goalEq_at. Combining fullRowSound_source and actual satCode equality substitutivity derives (S(v,A)=1). This theorem covers arbitrary **paid prefix queries** to the goal receipt, not yet arbitrary numerical goal indices without a prefix witness; proof-row indices themselves are unrestricted numerical indices within the paid bound.

## Scope / next bridge

This closes the old global receipt soundness hole in the actual historical printed source. The helper base aggregate is an explicit hypothesis meaning every base mask passes under the assignment, not a new computational hardness premise. The remaining proof-preserving native construction must prove that the physical compiled witness-extension/transport supplies this aggregate for original and generated premises, and use the exact goal soundness with the actual receipt compiler and paid Q record. The original E/U/R term compilation and bounded native chronology must then be composed to get the ordinary PV proof of actual Q passing transport. General conventional D independence under P≠NP alone or with a credible widely accepted extra premise remains open.

## Replay

19 named D2138 proofs report only propext and Quot.sound, no sorryAx. Exact historical concatenation uses D2130 extraction, retaining all prior original source/printed bodies. Controls use a three-row literal receipt: clauses 5 (input), 6 (input), 4 (resolution pivot 0/1); width carrier w=4 (3-bit fields). The accepted goal refers to literal row index 2 and exact mask 4. All four assignments are exercised, with two valid base assignments, both yielding full row/goal satisfaction. A forged desired mask is rejected. Controls.lean additionally uses an eager evaluator of the identical formed Code constructors, matching the original direct evaluator on the small resolution control; it caches argument evaluations only and is a finite control, not a proof premise. DirectControls.lean runs the same three-row control solely with original evalCode (slower). Both yielded accepted proof/goal (1,1), true exhaustive implication, assignment triples [(1,1,1),(1,1,1),(0,0,0),(0,0,0)], and rejected forged goal 0.

Full replay: from bounded-repro run `python research/atg/continuation/C2137_C2144/D2138/extract.py` then pinned Lean 4.26.0 on `/tmp/D2138-Object.lean`. For the slower original finite controls, substitute DirectControls.lean for Controls.lean in the generated file (the theorem body remains unchanged). The recorded direct.log is the separate replay importing the exact D2130 base extract plus GlobalSound.lean and the direct controls.
