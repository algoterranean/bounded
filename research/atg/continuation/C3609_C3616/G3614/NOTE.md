# G3614 — actual intrinsic bare proof-system soundness in true-open models

C3606's split of the exact original BinaryTDec uses all models of the true universally closed open formed formulas (UOpen). To route a hypothetical bare proof into this source, we must check the original proof calculus, not just assume every actual axiom is open. The literal BinaryPVProof.Ax includes actual PIND, with a base, universal binary-parent step and universal conclusion; its base12, term and notation axioms are open. The current target is soundness of that exact historical calculus in **every UOpen** model.

## Actual least-halving selector (checked)

For arbitrary formed open p:[u,parameters] construct a literal probe p(msp(x,i),parameters) with context [i,x,parameters]. This uses actual term substitution into p, not an arbitrary FP-symbol alias or truth oracle. The old selTerm_first is an actual bounded formed search. Let i be the least index with p(msp(x,i),parameters) true, searching only 0≤i≤|x|. If p(0) true and p(x) false, such index exists since msp_after_size gives msp(x,|x|)=0, and i>0 since msp(x,0)=x. The actual term boundary3614 returns b=msp(x,i−1) with predT's checked predecessor. By first-true minimality p(b) is false, whereas p(msp(b,1)) is true by the checked msp_next identity. This works even for arbitrary nonmonotone p and all free parameters. probe_standard3614 and boundary_standard3614 both kernel checked. The archive already contains a different actual formed halving witness in BinaryPVHalvingWitness1071; the present least-index construction is not claimed as a new search algorithm or new general theorem about induction.

Native controls compare 21,845 arbitrary finite Boolean truth patterns on complete small halving chains, including 20,052 with multiple true-to-false boundary choices, and 57,211 parameterized arithmetic predicate cases. These are finite Python differential controls, not extracted Lean or a substitute for the universal proof.

## Actual open-law transport

The literal boundaryLaw3614 substitutes both the constructed boundary and its binary parent into p; its premise is p(0) and not p(x). Every standard instantiation satisfies it by the checked actual selector. Thus a UOpen model inherits the one actual open implication for each p. If the actual PIND base and all binary-parent steps hold in such a model, assume a failing y. Evaluate the literal boundary term on y and the original parameters, giving b. The transferred implication gives p(parent(b)) and not p(b); the actual PIND step at b contradicts this. This handles the actual syntactic pindParent, via checked env substitution/parent_env. There is no externally postulated induction on arbitrary nonstandard elements.

For the remaining literal Ax constructors, the existing basic_standard, termAxiom_standard and notationAxioms_standard all certify actual open standard truths, so UOpen directly implies them. From the archived BinaryPVProof.sound, any actual Derives proof in this language with valid context is sound in each UOpen model, and hence any closed proof is valid there.

This is a checked-language representation/transfer objective, not a novel broad fact that universal true PV extensions include induction. It does not yet prove the C3606 true-open split laws from the axioms of bare PV, nor provide a positive/negative model of the conventional sentence. It allows transfer **from** a proof in the exact historical Ax to all UOpen models, never the reverse. Claims about textbook VPV/PV1 not using this exact intrinsic language still require the previously discussed representation/interpretation bridge.

## Connection to ordinary P vs NP proof source

Given the exact historical closed BinaryTDec, a hypothetical bare proof of its negation now has the truth in all UOpen models needed for C3606. By external classical first-order completeness applied to the universally closed open true theory U, such a proof implies U proves the negation. C3606's actual split and external Herbrand analysis then give the finite baseline-query and direct witnessed false-NO test form in the same language, including full physical unary time; this does not assume the open PIND schema is a universal-open axiom. Conversely, any actual UOpen model of D refutes bare negative provability by soundness. If standard D is false, the standard model also refutes bare positive provability; then the two-model result is genuine conditional independence of the original D from the exact historical Ax. The existence of the required opposite-truth UOpen model under P≠NP alone or another consensus premise is still open.

No commit/push. No new unconditional independence or verified arbitrary-textbook derivability converse.

Final replay of BoundaryPIND3614 passed all eight printed endpoints (no errors/sorryAx): headMap_exact3614, half_value3614, boundaryLaw_exact3614, boundaryLaw_standard3614, pind_UOpen3614, axioms_UOpen3614, proof_sound_UOpen3614, closed_sound_UOpen3614. In particular:

    axioms_UOpen3614 HU p hp : ∀ x, Holds P x p
      where hp : ATG.BinaryPVProof.Ax p

    closed_sound_UOpen3614 HU h : Holds P Fin.elim0 p
      where h : ATG.BinaryPVProof.Derives [] p.

Thus actual negative-D proof soundness no longer depends on incorrectly treating PIND as an open universally quantified axiom. The proof uses explicit intrinsic formation of the needed local witness and the archived actual general first-order proof soundness theorem.

ProofTransport3614 also passed all eight endpoints. In exact historical syntax, a bare derivation of BinaryTDec forces the actual paid split in every UOpen model; a bare derivation of not BinaryTDec forces the precise C3606 per-candidate disjunction (no possible paid baseline for some F OR a concrete actual witnessed false NO). With baseline totality the latter is forced. The two model-independent nonproof directions and both orientations of the standard/opposite model conditional independence theorem are checked. The standard hypotheses are expressed literally as Holds/¬Holds of the original closed formula, avoiding an additional informal standard-equivalence claim in this file. The earlier archived standard interpretation is what supplies the ordinary P=NP/P≠NP reading. Neither new positive nor negative model is asserted.

## Stronger optional exact induction result (checked)

The archive additionally contains BinaryPVBisectionWitness1071.witness_spec, which maintains a true/failing bracket in |y| length steps and does not require monotonicity. SharpSuccessor3614 converts an arbitrary actual formed open formula to its actual Boolean formed Code using sharpTest and its checked standard specification. Composing the archived bisection witness with this Boolean Code gives an actual term b such that p(0) and not p(y) imply p(b) and not p(b+1). The explicit standard-true open successor-boundary implication transfers to every UOpen model. Consequently each UOpen model satisfies full successor induction for each actual intrinsic open formula with all parameters (open_successor_ind_UOpen3614). The actual Sharp syntax compiles to a literal open OTest in every UOpen model by the previously checked sharp_test_model, so the same argument proves successor induction for arbitrary actual Sharp formulas (sharp_successor_ind_UOpen3614). This is a precise model-theoretic extension to this sharply bounded grammar; no Sigma_1^b induction or arbitrary BForm induction is inferred, and no blanket stronger textbook axiom-system interpretation is asserted. Prior archive already contains the bisection witness; the new checked application is the all-UOpen induction law with the actual formula compiler.

Optional differential controls on the exact bisection recurrence: 4,095 arbitrary small Boolean interval patterns, 4,017 multiple boundaries, 22,936 parameterized arithmetic brackets. Again not extraction. All six principal SharpSuccessor3614 checks passed.

Final: 24 new principal checks, zero axiom-free, four modules, no errors/warnings/sorryAx. Full role and object hashes checked. No drafts or commit/push.
