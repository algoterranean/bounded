import AssignmentEnds3157
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957 ATG.TwoSorted
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C
local notation "B" => expanded_beta A C
local notation "L" => expanded_length_laws A C
include P in
theorem powTwoPos3165(n p:A.α)(hp:PowGraph A P (twoA A) n p):ltP A A.zero p:=by
  have hz:(M).length A.zero=A.zero:=(((actualWordGraphs E H B I Q L).len_exact _ _).mp (Or.inl ⟨rfl,rfl⟩)).symm
  exact (numeric_lt_power_iff A P A.zero n p hp).mpr
    (length_le_div_zero A P A.zero n (hz.symm ▸ zero_le A C n))

include P in
theorem lastAssignment3165(n p r x:A.α)
    (hp:PowGraph A P (twoA A) n p)(hr:PowGraph A P (twoA A) (A.succ n) r)
    (hlen:(M).length x=A.succ n)(he:A.succ x=r):
    lowerOnes2941 A P x n:=by
  obtain ⟨cut,hcut,hlow,hcase⟩:=firstZero2949 A P x n
  rcases (le_lt_or_eq A C _ _).mp hcut with hlt|hEq
  · have hzero:¬(M).bit cut x:=hcase.resolve_left (fun h=>ATG.PAResearch.L2525.lt_irrefl A C _ (h ▸ hlt))
    have hrlen: (M).length r=A.succ (A.succ n):=by
      have hh:=assignmentIndex2941 A P (A.succ n) r A.zero hr (powTwoPos3165 A P _ _ hr)
      rw [(C).add0] at hh
      exact hh
    have hb:(M).bit (A.succ n) (A.succ x):=by rw [he];exact actual_last_bit A P r (A.succ n) hrlen
    rcases (actualRipple2941 A P (A.succ n) x).mp hb with ⟨hbit,_⟩|⟨_,hones⟩
    · exact False.elim (bitBeyond3157 A P x _ (hlen.symm ▸ le_refl A C _) hbit)
    · exact False.elim (hzero (hones cut (lt_trans A C _ _ _ hlt (lt_self_succ A C _))))
  · exact hEq ▸ hlow
#print axioms powTwoPos3165
#print axioms lastAssignment3165
end ATG.PAResearch.L2781
