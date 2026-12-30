import NativeChecks2573
namespace ATG.PAResearch.L2573
set_option maxHeartbeats 1500000
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.PrefixVerifier
open PaperI.NativeFormula
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Direct extraction from the literal bounded verifier: assignment length
-- is cap+2 with cap≤token count≤marked input length. No parser soundness
-- or pre-assumed V0 model is used.
theorem global_assignment_bound (ν:NEnv M) (s:SEnv M)
    (h:Eval M ν s globalVerifierNFormula):
    leP A ((M).length (s 1)) (A.succ (A.succ (ν 0))) := by
  obtain ⟨cap,hcap,hrest⟩:=h.2.2.2
  have he: (M).length (s 1)=A.add (A.add cap (oneA A)) (oneA A):=hrest.1
  rw [add_one A C0,add_one A C0] at he
  rw [he]
  have hstep:leP A (A.succ cap) (A.succ (ν 0)):=
    (succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr hcap)
  exact (succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr hstep)

theorem raw_assignment_bound (ν:NEnv M) (z w:A.α)
    (h:Eval M ν (rawInputs M z w) actualRawVerifierFormula) :
    leP A ((M).length w) (A.succ (A.succ ((M).length z))) := by
  obtain ⟨N,hN,h⟩:=h
  rw [eval_appP] at h
  have hh:=global_assignment_bound A P _ _ h
  change leP A ((M).length w) (A.succ (A.succ N)) at hh
  have hstep:leP A (A.succ N) (A.succ ((M).length z)):=
    (succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr hN)
  exact le_trans A C0 _ _ _ hh ((succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr hstep))

theorem ordinary_assignment_bound (z w:A.α)
    (h:Eval M (fun _=>A.zero) (rawInputs M z w) ordinaryRawVerifierFormula):
    leP A ((M).length w) (A.succ (A.succ ((M).length z))) := by
  rcases h with h|h
  · exact raw_assignment_bound A P _ _ _ h
  · have h1:(M).length w=oneA A:=h.2.2.1
    rw [h1]
    exact (succ_le_lt A C0 _ _).mpr (succ_pos A C0 _)

theorem numeric_sat_bounded (z:A.α):NumericSat A P z ↔
    ∃ w,leP A ((M).length w) (A.succ (A.succ ((M).length z)))∧Check A P rawCheckD (rawEnv A z w) := by
  unfold NumericSat
  constructor
  · rintro ⟨w,h⟩
    have hr:Eval M (fun _=>A.zero) (rawInputs M z w) ordinaryRawVerifierFormula:=
      (rawCheck_exact A P z w).mp h
    exact ⟨w,ordinary_assignment_bound A P z w hr,h⟩
  · rintro ⟨w,_,h⟩;exact ⟨w,h⟩

#print axioms ordinary_assignment_bound
#print axioms numeric_sat_bounded
end ATG.PAResearch.L2573
