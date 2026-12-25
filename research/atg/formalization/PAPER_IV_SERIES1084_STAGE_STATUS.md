# C1084 — actual reference stage/power verifier bidirectional glue

Eight new modules, 37 named theorems, owner PASS with pinned Lean 4.26/Mathlib. No earlier source changes. This contribution establishes actual literal reference formula arithmetic-stage soundness and converse under checked gate-witness premises.

* Eval (30): exact numeral/arithmetic/address expression semantics, binder stability, logical subformula connectors, local clipping formula, and explicit primary stage/power address bounds.
* Pow (1): arbitrary Eval of the actual literal padded power formula implies PowNumeric, using standard semantics of actual addition/multiply/half/equality/comparison/parity and actual smallness bounds. No trusted claimed matrix/power values.
* Stage (1): arbitrary literal stage formula Eval implies StageNumeric, including both capped powers, actual stage transition arithmetic, exact final quotient/remainder and common returned bit; uses actual checked division/multiplication/addition.
* PowComplete (1): exact reverse logical implication from numeric power topology and the two actual accepted multiplication-gate witnesses at each positive-exponent row to literal Eval.
* StageComplete (1): reverse logical implication from StageNumeric and actual arena arithmetic subwitness acceptance predicates stageGateAccepted and both powGateAccepted to literal bounded formula Eval, no abstract gate equalities accepted in place of witnesses.
* ConcretePow (1): actual generated packed reference arena satisfies powGateAccepted for every active stage and all its power rows. Uses paper3's actual gate arena witness module and generated exact field retrieval: actual raw-square and raw-times multiplications checked in concrete witness.
* ConcreteStageComplete (1): specializes reverse bridge to actual staged checker arena and removes all context/binder-stability/power witness obligations. Given decoded global constant fields, actual StageNumeric, and actual stageGateAccepted, the real literal stage formula evaluates in standard list model.
* HeaderAdds (1): both actual generated header addition gates evaluate in the standard list model. Uses actual arena add witnesses and exact global field/gate locations.

Root's separate ReferenceSound combines stage soundness with checked literal header and core soundness to establish BinaryRefSound of the actual concrete R. Full binary independence requires BinaryRefComplete, assembled separately from generated numeric fields, concrete stage gates/header and retained actual packed arena. This file does not independently claim the complete result; consult final root audit.
