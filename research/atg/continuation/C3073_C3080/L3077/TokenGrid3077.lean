import RewindAnyGrid3077
import SpliceFrame3045
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem oneFrame3077(n T x row h p:A.α)(s:Nat)(hr:leP A row T):
    ∃W,(∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))∧
      RowFrame3021 A P q b n T x W row h (num M s) p A.zero:=by
  obtain ⟨W,_,_,hR,hF,_⟩:=rewindAnyGrid3077 A P n T x h row p s s
  have hf:=hF A.zero p (by rw [(C).add0];exact hr) (zero_add A C _)
  rw [(C).add0] at hf
  exact ⟨W,hR,hf⟩

include P in
theorem fourFrames3077(n T x row j p hnext pnext:A.α)(s0 s1 s2 s3:Nat)
    (hfinal:leP A (sc M (sc M (sc M row))) T):
    ∃W,(∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))∧
      Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      RowFrame3021 A P q b n T x W row (A.succ j) (num M s0) p A.zero∧
      RowFrame3021 A P q b n T x W (sc M row) (A.succ (A.succ j)) (num M s1) p A.zero∧
      RowFrame3021 A P q b n T x W (sc M (sc M row)) (A.succ (A.succ (A.succ j))) (num M s2) p A.zero∧
      RowFrame3021 A P q b n T x W (sc M (sc M (sc M row))) hnext (num M s3) pnext A.zero:=by
  let r1:=sc M row
  let r2:=sc M r1
  let r3:=sc M r2
  have hstep (z:A.α):ltP A z (sc M z):=by rw [scEq3005 A P];exact lt_self_succ A C _
  have le1:leP A r2 T:=le_trans A C _ _ _ (lt_le A _ _ (hstep r2)) hfinal
  have le0:leP A r1 T:=le_trans A C _ _ _ (lt_le A _ _ (hstep r1)) le1
  have ler:leP A row T:=le_trans A C _ _ _ (lt_le A _ _ (hstep row)) le0
  obtain ⟨W0,h0,f0⟩:=oneFrame3077 A P n T x row (A.succ j) p s0 ler
  obtain ⟨W1,_,f1⟩:=oneFrame3077 A P n T x r1 (A.succ (A.succ j)) p s1 le0
  obtain ⟨W2,_,f2⟩:=oneFrame3077 A P n T x r2 (A.succ (A.succ (A.succ j))) p s2 le1
  obtain ⟨W3,_,f3⟩:=oneFrame3077 A P n T x r3 hnext pnext s3 hfinal
  obtain ⟨W01,_,_,h01,l01,r01⟩:=spliceFrames3045 A P n T r1 W0 W1 h0
  have f01:=l01 _ _ _ _ _ _ ler (hstep row) f0
  have f11:=r01 _ _ _ _ _ _ le0 (le_refl A C _) f1
  obtain ⟨W012,_,_,h012,l012,r012⟩:=spliceFrames3045 A P n T r2 W01 W2 h01
  have lr2:=lt_trans A C _ _ _ (hstep row) (hstep r1)
  have f02:=l012 _ _ _ _ _ _ ler lr2 f01
  have f12:=l012 _ _ _ _ _ _ le0 (hstep r1) f11
  have f22:=r012 _ _ _ _ _ _ le1 (le_refl A C _) f2
  obtain ⟨W,_,hstat,hrank,l,r⟩:=spliceFrames3045 A P n T r3 W012 W3 h012
  refine ⟨W,hrank,hstat,?_,?_,?_,?_⟩
  · exact l _ _ _ _ _ _ ler (lt_trans A C _ _ _ lr2 (hstep r2)) f02
  · exact l _ _ _ _ _ _ le0 (lt_trans A C _ _ _ (hstep r1) (hstep r2)) f12
  · exact l _ _ _ _ _ _ le1 (hstep r2) f22
  · exact r _ _ _ _ _ _ hfinal (le_refl A C _) f3

#print axioms oneFrame3077
#print axioms fourFrames3077
end ATG.PAResearch.L2781
