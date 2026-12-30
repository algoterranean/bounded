import NativePA2533
namespace ATG.PAResearch.L2533
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith
variable (A : Arithmetic)
variable (P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C
local notation "L" => expanded_length_laws A C
local notation "B" => expanded_beta A C
local notation "M" => actual_PA_words A P

theorem rem_one_two : (E).rem (oneA A) (twoA A)=oneA A := by
  symm
  apply (remainder_unique A C _ _ _ (succ_pos A C _)).mp
  exact ⟨⟨A.zero,by rw [(C).mul0,zero_add A C]⟩,lt_self_succ A C _⟩

theorem rem_zero_two : (E).rem A.zero (twoA A)=A.zero := by
  symm
  apply (remainder_unique A C _ _ _ (succ_pos A C _)).mp
  exact ⟨⟨A.zero,by rw [(C).mul0,(C).add0]⟩,succ_pos A C _⟩

theorem actual_last_bit (z i:A.α) (he:(M).length z=A.succ i) :
    (M).bit i z := by
  have hl:LengthRel E Q z (A.succ i):=(actualWordGraphs E H B I Q L).len_exact _ _ |>.mpr he.symm
  rcases hl with ⟨_,h⟩|⟨j,h,hj⟩
  · exact False.elim ((C).noZero _ h)
  · have e:=(C).inj _ _ h
    subst j
    exact ⟨oneA A,hj,rem_one_two A P⟩

theorem actual_marked_nonzero (z:A.α) : MarkedI M z ↔ z≠A.zero := by
  constructor
  · rintro ⟨i,he,_⟩ hz
    subst z
    rw [actual_suc] at he
    have h0:LengthRel E Q A.zero (A.succ i):=(actualWordGraphs E H B I Q L).len_exact _ _ |>.mpr he.symm
    rcases h0 with ⟨_,h⟩|⟨j,_,hj⟩
    · exact (C).noZero _ h
    · exact highest_internal_no_zero E H I Q L _ hj
  · intro hz
    obtain ⟨i,hi⟩:=highest_internal_exists E H B I Q L z hz
    have he: A.succ i=(M).length z :=
      (actualWordGraphs E H B I Q L).len_exact _ _ |>.mp (Or.inr ⟨i,rfl,hi⟩)
    refine ⟨i,(actual_suc A P i).symm ▸ he.symm,?_⟩
    exact ⟨oneA A,hi,rem_one_two A P⟩

theorem actual_named_PA_nonzero (ρ:A.Env) :
    Arithmetic.feval A ρ PA_TDec ↔
    ∃ a : A.α,∃ d : A.α,leP A (oneA A) d ∧ ValidDecCodeI M a ∧
      ∀ z : A.α,z≠A.zero →
        (ClockedTerminalI M true a z d ∧ OrdinarySatI M z)∨
        (ClockedTerminalI M false a z d ∧ ¬OrdinarySatI M z) := by
  rw [actual_named_PA_semantics A P]
  unfold OrdinaryTDecI
  simp only [actual_marked_nonzero A P]
  rfl

#print axioms actual_last_bit
#print axioms actual_marked_nonzero
#print axioms actual_named_PA_nonzero
end ATG.PAResearch.L2533
