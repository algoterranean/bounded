import ReadScan3237
namespace ATG.PAResearch.L3237
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.L2581
open ATG.TwoSorted
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem moveTotal3237(old act i:A.α)(ho:leP A old i)(ha:leP A act (num M 2)):
    ∃new,leP A new (A.succ i)∧moveI M old new act:=by
  obtain ⟨k,hk,hk'⟩:=finiteIndex2973 A P act 2 ha
  have hs:k=0∨k=1∨k=2:=by omega
  have ho':leP A old (A.succ i):=le_trans A C _ _ _ ho (lt_le A _ _ (lt_self_succ A C i))
  rcases hs with rfl|rfl|rfl
  · rcases zero_or_succ A C old with hz|⟨v,hv⟩
    · exact ⟨A.zero,zero_le A C _,Or.inl ⟨hk',Or.inl ⟨hz,rfl⟩⟩⟩
    · have hh:leP A v (A.succ i):=le_trans A C _ _ _
        (lt_le A _ _ (hv.symm ▸ lt_self_succ A C v)) ho'
      exact ⟨v,hh,Or.inl ⟨hk',Or.inr (hv.trans (scEq3005 A P v).symm)⟩⟩
  · exact ⟨old,ho',Or.inr (Or.inl ⟨hk'.trans (zero_add A C _),rfl⟩)⟩
  · exact ⟨A.succ old,succ_mono A P _ _ ho,Or.inr (Or.inr ⟨hk',(scEq3005 A P old).symm⟩)⟩
include P in
theorem inputMoveTotal3237(old act lim:A.α)(ho:leP A old lim)(ha:leP A act (num M 2)):
    ∃new,leP A new lim∧inputMoveI M old new act lim:=by
  obtain ⟨k,hk,hk'⟩:=finiteIndex2973 A P act 2 ha
  have hs:k=0∨k=1∨k=2:=by omega
  rcases hs with rfl|rfl|rfl
  · rcases zero_or_succ A C old with hz|⟨v,hv⟩
    · exact ⟨A.zero,zero_le A C _,Or.inl ⟨hk',Or.inl ⟨hz,rfl⟩⟩⟩
    · have hh:leP A v lim:=le_trans A C _ _ _
        (lt_le A _ _ (hv.symm ▸ lt_self_succ A C v)) ho
      exact ⟨v,hh,Or.inl ⟨hk',Or.inr (hv.trans (scEq3005 A P v).symm)⟩⟩
  · exact ⟨old,ho,Or.inr (Or.inl ⟨hk'.trans (zero_add A C _),rfl⟩)⟩
  · rcases (le_lt_or_eq A C _ _).mp ho with hl|he
    · exact ⟨A.succ old,(succ_le_lt A C _ _).mpr hl,Or.inr (Or.inr ⟨hk',
        Or.inr ⟨(strictPA3085 A P _ _).mpr hl,(scEq3005 A P old).symm⟩⟩)⟩
    · exact ⟨old,ho,Or.inr (Or.inr ⟨hk',Or.inl ⟨he,rfl⟩⟩)⟩
#print axioms moveTotal3237
#print axioms inputMoveTotal3237
end ATG.PAResearch.L3237
