import TokenData3037
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- At actual end-of-input and complete token boundary, only modes0/1
-- accept. Pending clause/sign/stroke modes reject with tape held.
theorem parserEndMeta3061(m w:Nat)(hm:m<8)(hw:w<3):
    liveDest3029 (base m) 3 w=(if m<2 then 66 else 67)∧
      liveActions3029 (base m) 3 w=[w,0,0,0,0,1,1,1,1,1,1]:=by
  have hs:base m<Q:=by unfold base Q;omega
  have hdiv:(base m-10)/7=m:=by unfold base;omega
  have hmod:(base m-10)%7=0:=by unfold base;omega
  have he:base m≠0∧base m≠1∧base m≠2∧base m≠3∧base m≠6∧base m≠7∧base m≠8∧¬base m<10:=by unfold base;omega
  have hraw:actionRaw (base m) 3 w=hold (if m<2 then yes else no) w:=by
    simp [actionRaw,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2,hdiv,hmod]
    split <;> rfl
  have ha:=action_unclamped (base m) 3 w hs (by decide) hw
  rw [hraw] at ha
  unfold liveDest3029 liveActions3029 ATG.PaperII.PCMDecisionCounter.row
  change (action (base m) 3 w).dest=(if m<2 then 66 else 67)∧
    [(action (base m) 3 w).write,0,0,0,0,(action (base m) 3 w).inputMove,
     (action (base m) 3 w).workMove,1,1,1,1]=_
  rw [ha]
  by_cases h:m<2 <;> simp [h,hold,yes,no,Q]

include P in
theorem parserEndStep3061(n T x row p cursor W F:A.α)(m w:Nat)(hm:m<8)(hw:w<3)
    (hn:leP A n T)(hp:leP A p T)
    (hrank:∀z:Nat,z<476→((M).bit (num M z) W↔nativeRankMarked2981.getD z false=true))
    (f0:RowFrame3021 A P q b n T x W row (A.succ n) (num M (base m)) p cursor)
    (f1:RowFrame3021 A P q b n T x W (sc M row) (A.succ n) (num M (if m<2 then 66 else 67)) p cursor)
    (hread:pairAtI M W (cellAtI M q b n T row A.zero p) (num M w)):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  have hs:base m<66:=by unfold base;omega
  obtain ⟨dst,acts⟩:=parserEndMeta3061 m w hm hw
  refine frameStableLive3037 A P n T x (A.succ n) (A.succ n) row p p cursor W F (base m) 3 w hs (by decide) hw
    hn (le_refl A C _) (le_refl A C _) (Or.inr (Or.inl ⟨(scEq3005 A P n).symm,rfl⟩)) hp hp hrank f0 ?_ hread ?_ ?_ ?_
  · rw [dst];exact f1
  · rw [acts];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · rw [acts];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · rw [acts];rfl

#print axioms parserEndMeta3061
#print axioms parserEndStep3061
end ATG.PAResearch.L2781
