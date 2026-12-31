import CodeRows3229
namespace ATG.PAResearch.L3229
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem pairUnique3229(W a x y:A.α)
    (hx:pairAtI M W a x)(hy:pairAtI M W a y):x=y:=by
  rcases hx with ⟨rfl,hx0,hx1⟩|⟨rfl,hx0,hx1⟩|⟨rfl,hx0,hx1⟩ <;>
    rcases hy with ⟨rfl,hy0,hy1⟩|⟨rfl,hy0,hy1⟩|⟨rfl,hy0,hy1⟩ <;>
      first | rfl | exact False.elim (hx0 hy0) | exact False.elim (hy0 hx0) |
        exact False.elim (hx1 hy1) | exact False.elim (hy1 hx1)
include P in
theorem pairDecode3229(W a:A.α)(h:¬((M).bit a W∧(M).bit (sc M a) W)):
    ∃v,leP A v (num M 2)∧pairAtI M W a v∧∀w,pairAtI M W a w→w=v:=by
  classical
  by_cases h0:(M).bit a W
  · have hv:pairAtI M W a (num M 2):=Or.inr (Or.inr ⟨rfl,h0,fun h1=>h ⟨h0,h1⟩⟩)
    exact ⟨_,le_refl A C _,hv,fun w hw=>pairUnique3229 A P W a w _ hw hv⟩
  · by_cases h1:(M).bit (sc M a) W
    · have hv:pairAtI M W a (oneA A):=Or.inr (Or.inl ⟨rfl,h0,h1⟩)
      have hb:leP A (oneA A) (num M 2):=by
        rw [show oneA A=num M 1 from (zero_add A C _).symm];exact numMono2965 A P 1 2 (by decide)
      exact ⟨_,hb,hv,fun w hw=>pairUnique3229 A P W a w _ hw hv⟩
    · have hv:pairAtI M W a A.zero:=Or.inl ⟨rfl,h0,h1⟩
      exact ⟨_,zero_le A C _,hv,fun w hw=>pairUnique3229 A P W a w _ hw hv⟩
include P in
theorem codeActionDecode3229(q b E R r j:A.α)(h:CodeRows3229 A P q b E R)
    (hr:ltP A r (A.mul q (num M 972)))(hj:ltP A j (num M 11)):
    ∃v,leP A v (num M 2)∧pairAtI M E (actionAtI M q b r j) v∧
      ∀w,pairAtI M E (actionAtI M q b r j) w→w=v:=
  pairDecode3229 A P E _ (h.2 r hr j hj)
#print axioms pairUnique3229
#print axioms pairDecode3229
#print axioms codeActionDecode3229
end ATG.PAResearch.L3229
