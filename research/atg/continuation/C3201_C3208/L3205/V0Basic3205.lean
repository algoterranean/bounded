import PayloadUnique3205
import Length3205
import AssignmentEnds3157
import V0Syntax
namespace ATG.PAResearch.L3205
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.TwoSorted
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P

include P in
theorem actualV0Basic3205(p:Formula)(hp:p∈V0.basic):UniversalTruth M p:=by
  simp only [V0.basic,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals intro n s
  · change A.add (n 0) (oneA A)≠A.zero
    rw [add_one A C];exact (C).noZero _
  · change A.add (n 0) (oneA A)=A.add (n 1) (oneA A)→n 0=n 1
    simp only [add_one A C];exact (C).inj _ _
  · exact (C).add0 _
  · change A.add (n 0) (A.add (n 1) (oneA A))=A.add (A.add (n 0) (n 1)) (oneA A)
    rw [add_assoc A C]
  · exact (C).mul0 _
  · change A.mul (n 0) (A.add (n 1) (oneA A))=A.add (A.mul (n 0) (n 1)) (n 0)
    rw [add_one A C,(C).mulS]
  · intro h
    exact le_antisymm A C _ _ h.1 h.2
  · exact add_ge_left A _ _
  · exact zero_le A C _
  · exact le_total A C _ _
  · change (leP A (n 0) (n 1)→leP A (n 0) (A.add (n 1) (oneA A))∧n 0≠A.add (n 1) (oneA A))∧
       ((leP A (n 0) (A.add (n 1) (oneA A))∧n 0≠A.add (n 1) (oneA A))→leP A (n 0) (n 1))
    rw [add_one A C]
    constructor
    · intro h
      have ht:ltP A (n 0) (A.succ (n 1)):=(lt_succ_le A C _ _).mpr h
      exact ⟨lt_le A _ _ ht,fun he=>ATG.PAResearch.L2525.lt_irrefl A C _ (he ▸ ht)⟩
    · intro h
      exact (lt_succ_le A C _ _).mp (((le_lt_or_eq A C _ _).mp h.1).resolve_right h.2)
  · change n 0≠A.zero→∃v,leP A v (n 0)∧A.add v (oneA A)=n 0
    intro h
    obtain ⟨v,he⟩:=(zero_or_succ A C (n 0)).resolve_left h
    exact ⟨v,he.symm ▸ lt_le A _ _ (lt_self_succ A C v),(add_one A C v).trans he.symm⟩
  · change (M).bit (n 0) (s 0)→leP A (n 0) ((M).length (s 0))∧n 0≠(M).length (s 0)
    intro hb
    have hh:ltP A (n 0) ((M).length (s 0)):=by by_contra h;exact bitBeyond3157 A P _ _ (not_lt_le A C _ _ h) hb
    exact ⟨lt_le A _ _ hh,fun he=>ATG.PAResearch.L2525.lt_irrefl A C _ (he ▸ hh)⟩
  · change A.add (n 0) (oneA A)=(M).length (s 0)→(M).bit (n 0) (s 0)
    rw [add_one A C];exact fun h=>actual_last_bit A P _ _ h.symm
  · change ((M).length (s 0)=(M).length (s 1)∧∀i,leP A i ((M).length (s 0))→
      (leP A i ((M).length (s 0))∧i≠(M).length (s 0))→
      (((M).bit i (s 0)→(M).bit i (s 1))∧((M).bit i (s 1)→(M).bit i (s 0))))→s 0=s 1
    intro ⟨he,hbits⟩
    apply actual_payload_unique A P (s 0) (s 1) ((M).length (s 0))
      (length_le_div_zero A P _ _ (le_refl A C _)) (length_le_div_zero A P (s 1) ((M).length (s 0)) (by rw [←he];exact le_refl A C _))
    intro i hi
    have hh:leP A i ((M).length (s 0))∧i≠(M).length (s 0):=⟨lt_le A _ _ hi,fun he=>ATG.PAResearch.L2525.lt_irrefl A C _ (he ▸ hi)⟩
    exact ⟨(hbits i hh.1 hh).1,(hbits i hh.1 hh).2⟩
#print axioms actualV0Basic3205
end ATG.PAResearch.L3205
