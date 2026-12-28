# Cycle 1103 — native geometric witness verified internally

## Main advance
The native untagged sign-correlation matrix constructor now provably creates a rank-one sign-correlation witness in every model of the literal binary PV axioms with the explicit open and one-block ordinary-induction schemas. This is stronger than evaluating the witness on standard natural numbers. The actual capped lift and verifier have been reduced to the remaining local-optimum check.

For legal inputs, the actual formed `corrCode` has length at most n² and its bit (i,j) is the exclusive-or of the represented sign bits i and j. Its actual formed `rankT` accepts. For illegal inputs the actual capped lift is zero and the entire verifier accepts. Thus the previous universal residual is reduced to correctness of the local checker at a cost-minimizing assignment, not an assumed existence of a geometric witness.

## Verified components
- `GeoCutPVModelPackShift1103`: exact shift through power insertion, preservation of all earlier bits, endpoint and comparison from shifts.
- `GeoCutPVModelPacked1103`: the actual `packedCode` notation-recursive constructor stays within its cap, with shift-by-clock-length zero. `pack_stepM`, `pack_lengthM`.
- `GeoCutPVModelPackedBit1103`: actual bit correctness for every represented index below the clock, zero above, and a tighter length cap if the bit producer vanishes above a given index. `pack_bit_ltM`, `pack_bit_geM`, `pack_freeze_lengthM`.
- `GeoCutPVModelDigits1103`: unique literal quotient and remainder for row-major indices, exact XOR gauge identity.
- `GeoCutPVModelCorr1103`: exact `pairSignCode`, `corrCode`, row-major bit and rank equations (`corr_bitM`, `corr_rankM`).
- `GeoCutPVModelRank1103`: legal input checks and exact clock bounds; actual nested universal rank verifier accepts the constructed matrix (`corr_rank_acceptedM`).
- `GeoCutPVModelLift1103`: actual capped lift equals the original lift and `cappedLift_verifier_reductionM` gives full acceptance on invalid inputs and exact residual local-checker value on legal inputs. No cap fallback or external geometric primitive is assumed.
- `GeoCutPVModelSum1103`: exact actual guarded modular sum step and literal notation recursion, including cap, zero, and term interpretation.
- `GeoCutPVModelSumBound1103`: actual sum is at most clock length times the bounded entries. If modulus exceeds the full guarded bound, every active step adds the actual summand without modular wrap (`sum_active_unmoddedM`).

## Remaining proof 
Use the last sum theorem to verify actual cost and incident-sum entry bounds and exact local flip energy identities, then connect to the actual tight neighbor-selection loop. Complete the local checker at a cost minimum, substitute the C1103 capped-lift reduction into C1100's actual residual, and audit the exact induction-schema interpretation. No unrestricted induction, standard model shortcut, or universal correctness axiom added. This is a model-level proof layer and not yet bare T₂¹ derivability of Γ or a new unconditional complexity separation.

Nine modules, 71 new theorem declarations, 81 named declaration lines. Earlier source manifests remain unchanged; prior finite controls replay exactly.
