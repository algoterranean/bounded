import PieceGrid3021
import FinishFields3021
import CarryStep3005
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem overflowExisting3141(n T x h start F W:A.α)
    (hn:leP A n T)(hh:leP A h (A.succ n))
    (hpre:lowerOnes2941 A P x n)
    (hrow:leP A (A.add start (A.succ n)) T)(hp:leP A (A.succ n) T)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (hframes:∀k,leP A (A.add start k) T→leP A k n→
      RowFrame3021 A P q b n T x W (A.add start k) h (num M 6) (A.succ k) k)
    (htail:∀k,leP A (A.add start k) T→ltP A n k→
      RowFrame3021 A P q b n T x W (A.add start k) h (num M 67) (A.succ n) n):
    (∀k,ltP A k n→Eval M (stepEnvI M q b n T (A.add start k) A.zero) (stringsI M codeW W F)
        (dynStep .decision (free 4) 0))∧
      Eval M (stepEnvI M q b n T (A.add start n) A.zero) (stringsI M codeW W F)
        (dynStep .decision (free 4) 0):=by
  have hin:ltP A h (A.add n (num M 2)):=by
    have hnum:num M 2=A.succ (A.succ A.zero):=by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl
    rw [hnum,(C).addS,(C).addS,(C).add0]
    exact (lt_succ_le A C _ _).mpr hh
  have hsize(s:Nat)(hs:s<68):ltP A (num M s) (qSize2973 A P q):=by
    rw [qSize2973,←numAdd2973 A P,show num M (66+2)=A.succ (num M 67) from numSucc2973 A P 67]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  have hrows(k:A.α)(hk:leP A k (A.succ n)):leP A (A.add start k) T:=
    le_trans A C _ _ _ (add_mono_left A C _ _ start hk) hrow
  have hns:leP A n (A.succ n):=lt_le A _ _ (lt_self_succ A C _)
  have hp0:leP A n T:=le_trans A C _ _ _ hns hp
  refine ⟨?_,?_⟩
  · intro k hk
    have hk0:leP A k n:=lt_le A _ _ hk
    have hk1:leP A (A.succ k) n:=(succ_le_lt A C _ _).mpr hk
    have hk2:leP A (A.succ (A.succ k)) (A.succ n):=by
      obtain ⟨d,hd⟩:=hk1
      exact ⟨d,by rw [succ_add A C,hd]⟩
    have hp1:leP A (A.succ k) T:=le_trans A C _ _ _ hk1 hp0
    have hp2:leP A (A.succ (A.succ k)) T:=le_trans A C _ _ _ hk2 hp
    let row:=A.add start k
    have f0:=hframes k (hrows k (le_trans A C _ _ _ hk0 hns)) hk0
    have f1:=hframes (A.succ k) (hrows _ (le_trans A C _ _ _ hk1 hns)) hk1
    have f1':RowFrame3021 A P q b n T x W (sc M row) h (num M 6) (A.succ (A.succ k)) (A.succ k):=by
      rw [show sc M row=A.add start (A.succ k) from shiftedSucc2989 A P start k]
      exact f1
    obtain ⟨hs0,hs1,hi0,hi1,hw0,hw1,hheads,hblanks⟩:=frameFinishFields3021 A P n T x x W h (num M 6) row _ _ k (A.succ k) hn hin (hsize 6 (by decide)) hp1 hp2 f0 f1'
    exact carryFullStep3005 A P n T x h row k W F hh hk hp2 (hpre k hk) hrank
      ⟨hs0,hs1,hi0,hi1,hw0,hw1,hheads,hblanks,frameTape3021 A P q b n T x W row h _ _ _ f0,
        frameTape3021 A P q b n T x W (sc M row) h _ _ _ f1'⟩
  · let row:=A.add start n
    have f0:=hframes n (hrows n hns) (le_refl A C _)
    have f1:=htail (A.succ n) hrow (lt_self_succ A C _)
    have f1':RowFrame3021 A P q b n T x W (sc M row) h (num M 67) (A.succ n) n:=by
      rw [show sc M row=A.add start (A.succ n) from shiftedSucc2989 A P start n]
      exact f1
    exact overflowFullStep3013 A P n T x h row W F hh hp hrank
      (frameFinishFields3021 A P n T x x W h (num M 67) row _ _ n n hn hin (hsize 67 (by decide)) hp hp f0 f1')
      (frameTape3021 A P q b n T x W row h _ _ _ f0)
      (frameTape3021 A P q b n T x W (sc M row) h _ _ _ f1')

#print axioms overflowExisting3141
end ATG.PAResearch.L2781
