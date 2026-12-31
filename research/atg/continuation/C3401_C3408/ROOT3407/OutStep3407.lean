import OutRule3407
import OutputAdvance3379
namespace ATG.PAResearch.ROOT3407
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3205 ATG.PAResearch.Z3379
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The actual physical output action at a fixed selected row: silent
-- keeps old length; either emit trit increases length by exactly one.
def OutMotion3407(old new act:A.α):Prop:=
  (act=A.zero∧new=old)∨(act≠A.zero∧new=A.succ old)

include P in
theorem outMotionExists3407(old act i T:A.α)(ho:leP A old i)(hi:ltP A i T):
    ∃new,OutMotion3407 A old new act∧leP A new (A.succ i)∧leP A new T:=by
  classical
  have hi':leP A (A.succ i) T:=(succ_le_lt A C _ _).mpr hi
  by_cases hz:act=A.zero
  · have h:leP A old (A.succ i):=lt_le A _ _ ((lt_succ_le A C _ _).mpr ho)
    exact ⟨old,Or.inl ⟨hz,rfl⟩,h,le_trans A C _ _ _ h hi'⟩
  · have h:leP A (A.succ old) (A.succ i):=(succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr ho)
    exact ⟨A.succ old,Or.inr ⟨hz,rfl⟩,h,le_trans A C _ _ _ h hi'⟩

include P in
theorem outTail3407(old new act p:A.α)(hm:OutMotion3407 A old new act)
    (hle:leP A new p):
    ¬((ltP A p old∧True)∨(p=old∧act=num M 2)):=by
  have hon:leP A old new:=by
    rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact le_refl A C _
    · exact lt_le A _ _ (lt_self_succ A C _)
  rintro (⟨hp,_⟩|⟨rfl,ha⟩)
  · exact lt_not_le A C _ _ hp (le_trans A C _ _ _ hon hle)
  · rcases hm with ⟨hz,rfl⟩|⟨_,rfl⟩
    · have he:num M 2=num M 0:=ha.symm.trans hz
      have he':(2:Nat)=0:=numInj2981 A P he
      contradiction
    · exact lt_not_le A C _ _ (lt_self_succ A C _) hle

-- Input is the exact packed output coordinates in the actual common grid,
-- not a semantic output object. We recover real sOutputShape and sNextOut.
include P in
theorem outPackedStep3407(q b n T i r e V old new act:A.α)
    (hi:ltP A i T)(ho:sOutputShape M q b n T i V)
    (hOld:leP A old T)(hHot:(M).bit (sOutLen M q b n T i old) V)
    (hNew:leP A new T)(hm:OutMotion3407 A old new act)
    (ha:leP A act (num M 2))(hAct:pairAtI M e (sAction M q b r (num M 5)) act)
    (hlen:∀p,leP A p T→((M).bit (sOutLen M q b n T (sc M i) p) V↔p=new))
    (hbit:∀p,leP A p T→((M).bit (sOutBit M q b n T (sc M i) p) V↔
      (ltP A p old∧(M).bit (sOutBit M q b n T i p) V)∨(p=old∧act=num M 2))):
    sOutputShape M q b n T (sc M i) V∧sNextOut M q b n T i r e V:=by
  obtain ⟨l,hli,hlT,hL,_⟩:=ho
  have he:old=l:=(hL old hOld).mp hHot
  subst l
  have hn:leP A new (sc M i):=by
    rw [scEq3005 A P]
    rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact lt_le A _ _ ((lt_succ_le A C _ _).mpr hli)
    · exact (succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr hli)
  refine ⟨⟨new,hn,hNew,hlen,?_⟩,⟨old,hOld,hHot,new,hNew,(hlen new hNew).mpr rfl,
    act,ha,hAct,?_,?_⟩⟩
  · intro p hp hle hb
    rcases (hbit p hp).mp hb with ⟨h,_⟩|h
    · exact outTail3407 A P old new act p hm hle (Or.inl ⟨h,trivial⟩)
    · exact outTail3407 A P old new act p hm hle (Or.inr h)
  · rcases hm with ⟨hz,he⟩|⟨hne,he⟩
    · exact Or.inl ⟨hz,he⟩
    · refine Or.inr ⟨hne,by rw [scEq3005 A P]; exact he,?_⟩
      rw [hbit old hOld]
      constructor
      · rintro (⟨h,_⟩|⟨_,h⟩)
        · exact False.elim (lt_irrefl A C _ h)
        · exact h
      · intro h;exact Or.inr ⟨rfl,h⟩
  · intro p hp hlt
    have hlt':ltP A p old:=(strictPA3085 A P _ _).mp hlt
    rw [hbit p hp]
    constructor
    · intro h;exact Or.inl ⟨hlt',h⟩
    · rintro (⟨_,h⟩|⟨he,_⟩)
      · exact h
      · subst p;exact False.elim (lt_irrefl A C _ hlt')

#print axioms outMotionExists3407
#print axioms outTail3407
#print axioms outPackedStep3407
end ATG.PAResearch.ROOT3407
