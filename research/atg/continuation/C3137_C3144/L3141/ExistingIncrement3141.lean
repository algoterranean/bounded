import FusedGrid3045
import RewindStep3037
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
theorem incrementExisting3141(n T x h start cut F W:A.α)
    (hn:leP A n T)(hh:leP A h (A.succ n))(hc:ltP A cut n)
    (hpre:lowerOnes2941 A P x cut)(hz:¬(M).bit cut x)
    (hfinal:leP A (A.add (A.add start (A.succ cut)) (A.succ cut)) T)
    (hrank:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))
    (hframes:∀k,leP A (A.add start k) T→leP A k cut→
      RowFrame3021 A P q b n T x W (A.add start k) h (num M 6) (A.succ k) k)
    (hrew:∀k p,leP A (A.add (A.add start (A.succ cut)) k) T→A.add k p=cut→
      RowFrame3021 A P q b n T (A.succ x) W (A.add (A.add start (A.succ cut)) k) h (num M 2) p A.zero)
    (hexit:∀k,leP A (A.add (A.add start (A.succ cut)) k) T→ltP A cut k→
      RowFrame3021 A P q b n T (A.succ x) W (A.add (A.add start (A.succ cut)) k) h (num M 3) A.zero A.zero):
    let R:=A.add start (A.succ cut)
    (∀k,ltP A k cut→Eval M (stepEnvI M q b n T (A.add start k) A.zero) (stringsI M codeW W F)
        (dynStep .decision (free 4) 0))∧
      Eval M (stepEnvI M q b n T (A.add start cut) A.zero) (stringsI M codeW W F)
        (dynStep .decision (free 4) 0)∧
      (∀k,ltP A k cut→Eval M (stepEnvI M q b n T (A.add R k) A.zero) (stringsI M codeW W F)
        (dynStep .decision (free 4) 0))∧
      Eval M (stepEnvI M q b n T (A.add R cut) A.zero) (stringsI M codeW W F)
        (dynStep .decision (free 4) 0):=by
  dsimp only
  let R:=A.add start (A.succ cut)
  have hrow:leP A R T:=le_trans A C _ _ _ (add_ge_left A _ _) hfinal
  have hp:leP A (A.succ cut) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hc) hn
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
  have hrewrows(k:A.α)(hk:leP A k (A.succ cut)):leP A (A.add R k) T:=
    le_trans A C _ _ _ (add_mono_left A C _ _ R hk) hfinal
  refine ⟨?_,?_,?_,?_⟩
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
    have hR0:leP A (A.add R A.zero) T:=by rw [(C).add0];exact hrow
    have f1:=hrew A.zero cut hR0 (zero_add A C cut)
    have f1':RowFrame3021 A P q b n T (A.succ x) W (sc M row) h (num M 2) cut A.zero:=by
      rw [show sc M row=A.add start (A.succ cut) from shiftedSucc2989 A P start cut]
      change RowFrame3021 A P q b n T (A.succ x) W R h (num M 2) cut A.zero
      rw [(C).add0] at f1
      exact f1
    exact falseFullStep3013 A P n T x h row cut W F hc hh hp hpre hz hrank
      (frameFinishFields3021 A P n T x (A.succ x) W h (num M 2) row _ _ cut A.zero hn hin (hsize 2 (by decide)) hp hp0 f0 f1')
      (frameTape3021 A P q b n T x W row h _ _ _ f0)
      (frameTape3021 A P q b n T (A.succ x) W (sc M row) h _ _ _ f1')

  · intro k hk
    have hk0:=hk
    obtain ⟨j,he⟩:=hk0
    have he':A.add (A.succ k) j=cut:=by
      rw [succ_add A C,←(C).addS]
      exact he
    have hj:ltP A j n:=lt_trans A C _ _ _
      (by
        have h1:leP A (A.succ j) cut:=he ▸ add_ge_right A C k (A.succ j)
        exact (succ_le_lt A C _ _).mp h1) hc
    have hp:leP A (A.succ j) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hj) hn
    have f0:=hrew k (A.succ j) (hrewrows k (le_trans A C _ _ _ (lt_le A _ _ hk) hcut)) he
    have f1:=hrew (A.succ k) j (hrewrows _ (le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hk) hcut)) he'
    have f1':RowFrame3021 A P q b n T (A.succ x) W (sc M (A.add R k)) h (num M 2) j A.zero:=by
      rw [shiftedSucc2989 A P]
      exact f1
    exact rewindLeft3037 A P n T (A.succ x) h (A.add R k) j W F hn hh hj hp hrank f0 f1'
  · have f0:=hrew cut A.zero (hrewrows cut hcut) ((C).add0 cut)
    have f1:=hexit (A.succ cut) hfinal (lt_self_succ A C _)
    have f1':RowFrame3021 A P q b n T (A.succ x) W (sc M (A.add R cut)) h (num M 3) A.zero A.zero:=by
      rw [shiftedSucc2989 A P]
      exact f1
    exact rewindExit3037 A P n T (A.succ x) h (A.add R cut) W F hn hh hrank f0 f1'

#print axioms incrementExisting3141
end ATG.PAResearch.L2781
