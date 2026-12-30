# L2717 — literal relational PA proof trace and all-model HBL2 closure

## New literal proof predicate

Previous PlusAccept/ProvPlus from L2709 came from a general PR graph choice. Although standard/numeralwise exact, those graph choices did not preserve external program identities automatically at nonstandard inputs. L2717 constructs a new explicit proof predicate, not an unjustified assertion of equivalence in nonstandard models to the earlier graph.

Leaf2717: leafOK is literally corrected checkLinePlus on empty previous list, same actual tags0..18, exact original numerical formula code comparison. All previous-reference rules fail on an empty list. This leaf-only checker is PR; use actual literal Sigma1 total graph from L2701. LeafD accepts a formula code via existential actual leaf instruction, exactly standard leaf-check success. LeafRel arbitrary carrier depends ONLY on that formula code, not a whole proof context.

Trace2717: pure literal Sigma1 formulas LocalD, traceD and ProvTrace. Coordinates of beta trace are conclusion Gödel numbers, in chronological (forward) order. Every index k must either be a valid leaf, or one of three exact inference rules:
- MP: earlier i,j<k have codes impM(f,current), f;
- generalization: earlier i<k has code f and current is allM(f);
- contraposition: earlier i<k has impM(f,g), current has impM(negM(g),negM(f)).
impM/negM/allM are literal pure PA-polynomial operations built from the actual native historical mod-5/squared-displacement formula codes. Existential witnesses include raw operand codes; no standardness imposed on proof history length or any of its coordinates. Exact arbitrary-carrier semantic equivalence of each local formula, trace formula and existential ProvTrace verified. Sigma certificates use prior beta and bounded-quantifier witness collection lemmas, not new arbitrary truth atoms.

## Genuine all-model HBL2 semantic closure

Concat2717: actual copyD formula expresses concatenation of a first coded trace of last index n and first m entries of a second coded trace. Pure PA literal induction on arbitrary (including nonstandard) m proves witnesses exist using actual beta append. Verified arithmetic index decomposition; copied local proof lines preserve witnesses under shift and lookup agreement, independent of unproved equivalence of PR functions in nonstandard models. Local MP/Gen/Contra references are explicitly transported, leaf formulas unchanged.

TraceClosure2717: append actual new proof line, copy both accepted traces, append MP with the pair of original final coordinates. For EVERY genuine PA model, arb (possibly nonstandard) formula codes f,g:
  ProvRel(impM(f,g)) and ProvRel(f) imply ProvRel(g).
This includes arbitrary internal/nonstandard proof witnesses, not just standard proofs or numeral transformations. Analogous Gen and Contra. trace_HBL2_semantic proves the corresponding actual literal formula under all models and all environments/parameter terms. This is a genuine semantic HBL2 closure result for the new relational predicate.

## Exact standard proof correspondence

TraceStandard2717: imp_shape checks actual historical code arithmetic, including arbitrary raw operand codes. For each standard trace index, strong induction recovers an actual well-formed native formula and corrected PAProofPlus derivation. Leaf case uses actual empty-checker soundness, MP case uses native code shape and injectivity to recover actual antecedent/conclusion and match prior proof, Gen/Contra exact. Conversely every corrected derivation serializes to a standard trace (leaf singleton + proved closure). Thus standard:
  ProvRel(gnumDF f) iff PAProofPlus f iff exists accepted numericProofPlus p (gnumDF f) iff explicit HilbertPA f.
This verifies standard proof equivalence, not merely same answer on selected examples.

TraceHBL2717 separately applies standard exactness and Sigma transfer to H1, and actual all-model HBL2 to fixed standard numeral formula codes, with arithmetic embedding of historical impM. Standard consistency assertion for this new trace. Final verified status below.

## Boundaries

This is semantic HBL2 for a literal proof predicate in all genuine PA models; by the standard external completeness theorem for the explicit classical first-order Hilbert presentation and its textbook correspondence it gives PA provability of the HBL2 sentence. We do not claim a Lean-formalized general FOL completeness theorem or actual internal derivability of every proof checker transformation. In particular HBL3 remains: internal positive Sigma1 truth-to-proof construction, with beta checkable bounded truth witnesses, numeral/substitution/diagonalization syntax and proof graph. H1 standard theorem-to-semantic-provability is meaningful but not the missing HBL3. New trace predicate standard-equivalent to actual corrected checker, not claimed interchangeable in arbitrary models with earlier total-checker choice.

No proof of ¬D→Con(PA), no conventional PA/ZFC independence, no Gödel II applied to current predicate without HBL3 and conventional calculus correspondence. Do not conflate true standard consistency of a literal trace with nonstandard PA truth.

## Reproduction

From bounded-repro: replay.sh Leaf2717 Trace2717 Concat2717 TraceClosure2717 TraceStandard2717 TraceHBL2717, pinned Lean4.26 Mathlib cache, old actual arithmetic/PA objects and prior L2693/L2701/L2709. Final verified modules sealed below; early failed logs excluded. No public push.

Final verified seal: **32 clean endpoint audits across six modules** (Leaf 5, Trace 7, Concat 5, TraceClosure 6, TraceStandard 5, TraceHBL 4). All ordinary Lean axioms only, no sorryAx. Both arbitrary-term semantic HBL2 and fixed-formula-code semantic HBL2 checked, H1 semantic and standard trace consistency checked. No HBL3 or new independence result.
