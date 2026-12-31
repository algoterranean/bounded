import SkipLayoutBundle3603
import DestTable3523
namespace ATG.PAResearch.Z3619
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 1800000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem actualActionValue3619(q b e R r:A.α)(j:Nat)(hRows:SearchCodeRows3407 A P q b e R)
 (hr:ltP A r (A.mul q (num M 36)))(hj:j<6):
 let a:=2*actionHi3603 A P q b e r j+actionLo3603 A P q b e r j
 a≤2∧pairAtI M e (sAction M q b r (num M j)) (num M a)∧
 ∀v,pairAtI M e (sAction M q b r (num M j)) v→v=num M a:=by
 have hLegal:=hRows.2 r hr (num M j) (numLt3362 A P j 6 hj)
 obtain ⟨v,hv,hp,hUni⟩:=searchActionDecode3407 A P q b e R r (num M j) hRows hr (numLt3362 A P j 6 hj)
 have hAct:let a:=2*actionHi3603 A P q b e r j+actionLo3603 A P q b e r j
   a≤2∧pairAtI M e (sAction M q b r (num M j)) (num M a):=by
   dsimp only
   unfold actionHi3603 actionLo3603
   by_cases h1:(M).bit (sAction M q b r (num M j)) e <;> by_cases h2:(M).bit (sc M (sAction M q b r (num M j))) e
   · exact False.elim (hLegal ⟨h1,h2⟩)
   · simp only [if_pos h1,if_neg h2];exact ⟨by decide,Or.inr (Or.inr ⟨rfl,h1,h2⟩)⟩
   · simp only [if_neg h1,if_pos h2];exact ⟨by decide,Or.inr (Or.inl ⟨zero_add A C _,h1,h2⟩)⟩
   · simp only [if_neg h1,if_neg h2];exact ⟨by decide,Or.inl ⟨rfl,h1,h2⟩⟩
 exact ⟨hAct.1,hAct.2,fun x hx=>(hUni x hx).trans (hUni _ hAct.2).symm⟩
#print axioms actualActionValue3619
end ATG.PAResearch.Z3619
