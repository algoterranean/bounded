import CandidateRange3498
namespace ATG.PAResearch.L3498
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3321
open ATG.PAResearch.NativeDynamic2957 ATG.TwoSorted
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "p2" => powRun A P (twoA A)

def CarryWithin3498(x width:A.α):Prop:=
 Candidate3498 A P (A.succ x) width∧
 ∃cut,ltP A cut width∧lowerOnes2941 A P x cut∧¬(M).bit cut x∧(M).bit cut (A.succ x)∧
 (∀j,ltP A j cut→¬(M).bit j (A.succ x))∧
 (∀j,ltP A cut j→ltP A j width→((M).bit j (A.succ x)↔(M).bit j x))
def GrowWidth3498(x width n:A.α):Prop:=
 ltP A width n∧lowerOnes2941 A P x width∧A.succ x=p2 (A.succ width)∧
 Candidate3498 A P (A.succ x) (A.succ width)∧∀j,ltP A j (A.succ width)→¬(M).bit j (A.succ x)
def ExhaustWidth3498(x width n:A.α):Prop:=
 width=n∧lowerOnes2941 A P x width∧A.succ x=p2 (A.succ n)∧¬CandidateDomain3498 A P (A.succ x) n

-- Exactly the three distinct arithmetic cases for width-first
-- enumeration of marked candidates, including width zero.
include P in
theorem candidateAdvance3498(x width n:A.α)(hx:Candidate3498 A P x width)(hw:leP A width n):
 CarryWithin3498 A P x width∨GrowWidth3498 A P x width n∨ExhaustWidth3498 A P x width n:=by
 have hr:leP A (p2 width) x∧ltP A x (p2 (A.succ width)):=(candidateRange3498 A P x width).mp hx
 have hs:leP A (A.succ x) (p2 (A.succ width)):=(succ_le_lt A C _ _).mpr hr.2
 rcases (le_lt_or_eq A C _ _).mp hs with hn|he
 · have hLow:leP A (p2 width) (A.succ x):=le_trans A C _ _ _ hr.1 (lt_le A _ _ (lt_self_succ A C _))
   have hNext:Candidate3498 A P (A.succ x) width:=(candidateRange3498 A P _ _).mpr ⟨hLow,hn⟩
   obtain ⟨cut,hcut,hones,hzero⟩:=nonfinalCut3157 A P width _ _ x (powTwoGraph3498 A P width) (powTwoGraph3498 A P (A.succ width)) hx hn
   refine Or.inl ⟨hNext,cut,hcut,hones,hzero,(actualRipple2941 A P cut x).mpr (Or.inr ⟨hzero,hones⟩),?_,?_⟩
   · intro j hj hb
     have hpre:lowerOnes2941 A P x j:=fun k hk=>hones k (lt_trans A C _ _ _ hk hj)
     rcases (actualRipple2941 A P j x).mp hb with h|h
     · exact h.2 hpre
     · exact h.1 (hones j hj)
   · intro j hj _
     have hpre:¬lowerOnes2941 A P x j:=fun h=>hzero (h cut hj)
     rw [actualRipple2941 A P];simp [hpre]
 · have hOnes:=lastAssignment3165 A P width _ _ x (powTwoGraph3498 A P width) (powTwoGraph3498 A P (A.succ width)) hx he
   rcases (le_lt_or_eq A C _ _).mp hw with hlt|hEq
   · obtain ⟨y,hy,hzero⟩:=zeroAssignment3053 A P (A.succ width)
     have hY:=zeroAssignmentValue3157 A P (A.succ width) _ _ y
       (powTwoGraph3498 A P (A.succ width)) (powTwoGraph3498 A P (A.succ (A.succ width))) hy hzero
     have hXY:A.succ x=y:=he.trans hY.symm
     exact Or.inr (Or.inl ⟨hlt,hOnes,he,hXY ▸ hy,hXY ▸ hzero⟩)
   · subst width
     refine Or.inr (Or.inr ⟨rfl,hOnes,he,?_⟩)
     intro h
     have bad:=((candidateDomainRange3498 A P _ _).mp h).2
     rw [he] at bad
     exact lt_irrefl A C _ bad

-- Every successful arithmetic advance either remains at the same
-- width, moves to all-zero next-width payload, or reaches exact cutoff.
include P in
theorem candidateSuccessorDomain3498(x n:A.α)(hx:CandidateDomain3498 A P x n):
 CandidateDomain3498 A P (A.succ x) n∨A.succ x=p2 (A.succ n):=by
 obtain ⟨w,hw,hx⟩:=hx
 rcases candidateAdvance3498 A P x w n hx hw with h|h|h
 · exact Or.inl ⟨w,hw,h.1⟩
 · exact Or.inl ⟨A.succ w,(succ_le_lt A C _ _).mpr h.1,h.2.2.2.1⟩
 · exact Or.inr h.2.2.1

#print axioms candidateAdvance3498
#print axioms candidateSuccessorDomain3498
end ATG.PAResearch.L3498
