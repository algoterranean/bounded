import TokenData3037
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- Three real packed consecutive rows consume a real marked input
-- token; fourth row reflects actual tokenFinish action. No assumption
-- that input index or assignment tape length is a standard numeral.
include P in
theorem tokenRead3037(n T x row j p pnext hnext cursor W F:A.α)
    (m d e f w:Nat)(hm:m<8)(hd:d<2)(he:e<2)(hf:f<2)(hw:w<3)
    (hn:leP A n T)(hj:ltP A (A.succ (A.succ j)) n)
    (hp:leP A p T)(hpn:leP A pnext T)(hhn:leP A hnext (A.succ n))
    (hb0:dataBit3037 A P F j d)(hb1:dataBit3037 A P F (A.succ j) e)
    (hb2:dataBit3037 A P F (A.succ (A.succ j)) f)
    (hrank:∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))
    (fr0:RowFrame3021 A P q b n T x W row (A.succ j) (num M (base m)) p cursor)
    (fr1:RowFrame3021 A P q b n T x W (sc M row) (A.succ (A.succ j)) (num M (first m d)) p cursor)
    (fr2:RowFrame3021 A P q b n T x W (sc M (sc M row)) (A.succ (A.succ (A.succ j))) (num M (second m (2*d+e))) p cursor)
    (fr3:RowFrame3021 A P q b n T x W (sc M (sc M (sc M row))) hnext
      (num M (tokenFinish m (2*(2*d+e)+f) w).dest) pnext cursor)
    (hread:pairAtI M W (cellAtI M q b n T row A.zero p) (num M w))
    (him:inputMoveI M (A.succ (A.succ (A.succ j))) hnext (num M (tokenFinish m (2*(2*d+e)+f) w).inputMove) (sc M n))
    (hwm:moveI M p pnext (num M (tokenFinish m (2*(2*d+e)+f) w).workMove)):
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    Eval M (stepEnvI M q b n T (sc M row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    Eval M (stepEnvI M q b n T (sc M (sc M row)) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  have hj1:ltP A (A.succ j) n:=lt_trans A C _ _ _ (lt_self_succ A C _) hj
  have hj0:ltP A j n:=lt_trans A C _ _ _ (lt_self_succ A C _) hj1
  have hhead(k:A.α)(hk:ltP A k n):leP A (A.succ k) (A.succ n):=
    le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hk) (lt_le A _ _ (lt_self_succ A C _))
  have hs0:base m<66:=by unfold base;omega
  have hs1:first m d<66:=by unfold first base;omega
  have hs2:second m (2*d+e)<66:=by unfold second base;omega
  obtain ⟨dst0,act0⟩:=tokenFirstMeta3037 m d w hm hd hw
  obtain ⟨dst1,act1⟩:=tokenSecondMeta3037 m d e w hm hd he hw
  obtain ⟨dst2,act2⟩:=tokenThirdMeta3037 m (2*d+e) f w hm (by omega) hf hw
  have r1:pairAtI M W (cellAtI M q b n T (sc M row) A.zero p) (num M w):=
    (frameReadTransfer3037 A P n T x row (sc M row) _ _ _ _ p cursor W _ hp fr0 fr1).mp hread
  have r2:pairAtI M W (cellAtI M q b n T (sc M (sc M row)) A.zero p) (num M w):=
    (frameReadTransfer3037 A P n T x (sc M row) (sc M (sc M row)) _ _ _ _ p cursor W _ hp fr1 fr2).mp r1
  refine ⟨?_,?_,?_⟩
  · refine frameStableLive3037 A P n T x _ _ row p p cursor W F (base m) (d+1) w hs0 (by omega) hw hn
      (hhead j hj0) (hhead _ hj1) (dataSymbol3037 A P F n j d hj0 hb0) hp hp hrank fr0 ?_ hread ?_ ?_ ?_
    · rw [dst0];exact fr1
    · rw [act0];exact dataRight3037 A P n j hj0
    · rw [act0];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
    · rw [act0];rfl
  · refine frameStableLive3037 A P n T x _ _ (sc M row) p p cursor W F (first m d) (e+1) w hs1 (by omega) hw hn
      (hhead _ hj1) (hhead _ hj) (dataSymbol3037 A P F n _ e hj1 hb1) hp hp hrank fr1 ?_ r1 ?_ ?_ ?_
    · rw [dst1];exact fr2
    · rw [act1];exact dataRight3037 A P n _ hj1
    · rw [act1];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
    · rw [act1];rfl
  · refine frameStableLive3037 A P n T x _ hnext (sc M (sc M row)) p pnext cursor W F (second m (2*d+e)) (f+1) w hs2 (by omega) hw hn
      (hhead _ hj) hhn (dataSymbol3037 A P F n _ f hj hb2) hp hpn hrank fr2 ?_ r2 ?_ ?_ ?_
    · rw [dst2];exact fr3
    · rw [act2];exact him
    · rw [act2];exact hwm
    · rw [act2];rfl

#print axioms tokenRead3037
end ATG.PAResearch.L2781
