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
theorem falsePiece3021(n T x h start cut F:A.α)
    (hn:leP A n T)(hh:leP A h (A.succ n))(hc:ltP A cut n)
    (hpre:lowerOnes2941 A P x cut)(hz:¬(M).bit cut x)
    (hrow:leP A (A.add start (A.succ cut)) T)(hp:leP A (A.succ cut) T):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀k,ltP A k cut→Eval M (stepEnvI M q b n T (A.add start k) A.zero) (stringsI M codeW W F)
        (dynStep .decision (free 4) 0))∧
      Eval M (stepEnvI M q b n T (A.add start cut) A.zero) (stringsI M codeW W F)
        (dynStep .decision (free 4) 0):=by
  obtain ⟨W,_,hstatic,hrank,hframes,htail⟩:=pieceGrid3021 A P n T x h start cut (A.succ x) A.zero cut (num M 2)
  have hin:ltP A h (A.add n (num M 2)):=by
    have hnum:num M 2=A.succ (A.succ A.zero):=by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl
    rw [hnum,(C).addS,(C).addS,(C).add0]
    exact (lt_succ_le A C _ _).mpr hh
  have hsize(s:Nat)(hs:s<68):ltP A (num M s) (qSize2973 A P q):=by
    rw [qSize2973,←numAdd2973 A P,show num M (66+2)=A.succ (num M 67) from numSucc2973 A P 67]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  have hrows(k:A.α)(hk:leP A k (A.succ cut)):leP A (A.add start k) T:=
    le_trans A C _ _ _ (add_mono_left A C _ _ start hk) hrow
  have hcut:leP A cut (A.succ cut):=lt_le A _ _ (lt_self_succ A C _)
  have hp0:leP A cut T:=le_trans A C _ _ _ hcut hp
  refine ⟨W,hstatic,?_,?_⟩
  · intro k hk
    have hk0:leP A k cut:=lt_le A _ _ hk
    have hk1:leP A (A.succ k) cut:=(succ_le_lt A C _ _).mpr hk
    have hk2:leP A (A.succ (A.succ k)) (A.succ cut):=by
      obtain ⟨d,hd⟩:=hk1
      exact ⟨d,by rw [succ_add A C,hd]⟩
    have hp1:leP A (A.succ k) T:=le_trans A C _ _ _ hk1 hp0
    have hp2:leP A (A.succ (A.succ k)) T:=le_trans A C _ _ _ hk2 hp
    let row:=A.add start k
    have f0:=hframes k (hrows k (le_trans A C _ _ _ hk0 hcut)) hk0
    have f1:=hframes (A.succ k) (hrows _ (le_trans A C _ _ _ hk1 hcut)) hk1
    have f1':RowFrame3021 A P q b n T x W (sc M row) h (num M 6) (A.succ (A.succ k)) (A.succ k):=by
      rw [show sc M row=A.add start (A.succ k) from shiftedSucc2989 A P start k]
      exact f1
    obtain ⟨hs0,hs1,hi0,hi1,hw0,hw1,hheads,hblanks⟩:=frameFinishFields3021 A P n T x x W h (num M 6) row _ _ k (A.succ k) hn hin (hsize 6 (by decide)) hp1 hp2 f0 f1'
    exact carryFullStep3005 A P n T x h row k W F hh (lt_trans A C _ _ _ hk hc) hp2 (hpre k hk) hrank
      ⟨hs0,hs1,hi0,hi1,hw0,hw1,hheads,hblanks,frameTape3021 A P q b n T x W row h _ _ _ f0,
        frameTape3021 A P q b n T x W (sc M row) h _ _ _ f1'⟩
  · let row:=A.add start cut
    have f0:=hframes cut (hrows cut hcut) (le_refl A C _)
    have f1:=htail (A.succ cut) hrow (lt_self_succ A C _)
    have f1':RowFrame3021 A P q b n T (A.succ x) W (sc M row) h (num M 2) cut A.zero:=by
      rw [show sc M row=A.add start (A.succ cut) from shiftedSucc2989 A P start cut]
      exact f1
    exact falseFullStep3013 A P n T x h row cut W F hc hh hp hpre hz hrank
      (frameFinishFields3021 A P n T x (A.succ x) W h (num M 2) row _ _ cut A.zero hn hin (hsize 2 (by decide)) hp hp0 f0 f1')
      (frameTape3021 A P q b n T x W row h _ _ _ f0)
      (frameTape3021 A P q b n T (A.succ x) W (sc M row) h _ _ _ f1')

#print axioms falsePiece3021
end ATG.PAResearch.L2781
