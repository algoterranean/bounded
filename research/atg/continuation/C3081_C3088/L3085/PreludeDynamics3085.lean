import PreludeGrid3085
import SpliceInit3053
import ResetGrid3061
import ResetStep3061
import ScanEnd3053
import InitRun3053
import RewindStep3037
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

-- ONE actual packed W: start at absolute row0, allocate every false
-- cell by actual data scan, cross the end marker to state2, rewind all
-- assignment cells and exit at origin into state3.
include P in
theorem preludeDynamics3085(n T x W F:A.α)
    (hcomplete:leP A (A.add (A.add (A.succ (A.succ n)) (A.succ n)) (A.succ (A.succ n))) T)
    (hbits:∀j,ltP A j n→¬(M).bit j x)
    (hrank:∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))
    (f:PreludeFrames3085 A P n T x W):
    let R:=A.succ (A.succ n)
    let S:=A.add R (A.succ n)
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (dynInitial .decision 0)∧
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    (∀j,ltP A j n→Eval M (stepEnvI M q b n T (A.succ j) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
    Eval M (stepEnvI M q b n T (A.succ n) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    (∀k,ltP A k n→Eval M (stepEnvI M q b n T (A.add R k) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
    Eval M (stepEnvI M q b n T (A.add R n) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    (∀k,ltP A k (A.succ n)→Eval M (stepEnvI M q b n T (A.add S k) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
    Eval M (stepEnvI M q b n T (A.add S (A.succ n)) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    RowFrame3021 A P q b n T x W (A.add S (A.succ (A.succ n))) (oneA A) (num M (base 0)) A.zero A.zero:=by
  dsimp only
  let R:=A.succ (A.succ n)
  let S:=A.add R (A.succ n)
  have hfinal:leP A S T:=le_trans A C _ _ _ (add_ge_left A _ _) hcomplete
  have hR:leP A R T:=le_trans A C _ _ _ (add_ge_left A _ _) hfinal
  have hN:leP A (A.succ n) T:=le_trans A C _ _ _ (add_ge_right A C _ _) hfinal
  have hn:leP A n T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hN
  have hns:leP A n (A.succ n):=lt_le A _ _ (lt_self_succ A C _)
  have f0:=f.init
  have fs:=f.scan
  have fr:=f.rewind
  have resetFr:=f.reset
  have fparser:=f.finish
  have ft:RowFrame3021 A P q b n T x W S (A.succ n) (num M 3) A.zero A.zero:=by
    have hz:=resetFr A.zero (A.succ n) (zero_le A C _) (zero_add A C _)
    rw [(C).add0] at hz
    exact hz
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,fparser⟩
  · apply (initialExact3029 M q b n T codeW W F).mpr
    apply initRule3045 A P n T W
    intro off hoff
    rw [f0 off hoff]
    exact ⟨fun h=>h.elim id (fun ⟨p,hp,hp',_⟩=>False.elim (lt_not_le A C _ _ hp hp')),Or.inl⟩
  · have hp:leP A (oneA A) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr (succ_pos A C n)) hN
    have f1:ScanFrame3053 A P n T (sc M A.zero) A.zero (oneA A) (oneA A) (oneA A) W:=by
      rw [scEq3005 A P];exact fs A.zero (zero_le A C _)
    exact initStart3053 A P n T W F hp hrank f0 f1
  · intro j hj
    have hj':leP A (A.succ j) n:=(succ_le_lt A C _ _).mpr hj
    have hp:leP A (A.succ (A.succ j)) T:=by
      apply le_trans A C _ _ _ _ hN
      obtain ⟨u,hu⟩:=hj';exact ⟨u,by rw [succ_add A C,hu]⟩
    have f1:ScanFrame3053 A P n T (sc M (A.succ j)) (A.succ j) (A.succ (A.succ j)) (oneA A) (A.succ (A.succ j)) W:=by
      rw [scEq3005 A P];exact fs (A.succ j) hj'
    exact initDataFrame3053 A P n T (A.succ j) j W F hj hp hrank (fs j (lt_le A _ _ hj)) f1
  · have f1:=fr A.zero n (zero_le A C _) (zero_add A C n)
    rw [(C).add0] at f1
    have f1':RowFrame3021 A P q b n T x W (sc M (A.succ n)) (A.succ n) (num M 2) n A.zero:=by
      rw [scEq3005 A P];exact f1
    exact scanEnd3053 A P n T (A.succ n) x W F hN hbits hrank (fs n (le_refl A C _)) f1'
  · intro k hk
    have h0:=hk
    obtain ⟨j,he⟩:=h0
    have he':A.add (A.succ k) j=n:=by rw [succ_add A C,←(C).addS];exact he
    have hj:ltP A j n:=(succ_le_lt A C _ _).mp (he ▸ add_ge_right A C k (A.succ j))
    have hp:leP A (A.succ j) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hj) hn
    have f0:=fr k (A.succ j) (lt_le A _ _ hk) he
    have f1:=fr (A.succ k) j ((succ_le_lt A C _ _).mpr hk) he'
    have f1':RowFrame3021 A P q b n T x W (sc M (A.add R k)) (A.succ n) (num M 2) j A.zero:=by
      rw [shiftedSucc2989 A P];exact f1
    exact rewindLeft3037 A P n T x (A.succ n) (A.add R k) j W F hn (le_refl A C _) hj hp hrank f0 f1'
  · have f0:=fr n A.zero (le_refl A C _) ((C).add0 n)
    have f1':RowFrame3021 A P q b n T x W (sc M (A.add R n)) (A.succ n) (num M 3) A.zero A.zero:=by
      rw [shiftedSucc2989 A P];exact ft
    exact rewindExit3037 A P n T x (A.succ n) (A.add R n) W F hn (le_refl A C _) hrank f0 f1'

  · intro k hk
    have h0:=hk
    obtain ⟨j,he⟩:=h0
    have he':A.add (A.succ k) j=A.succ n:=by rw [succ_add A C,←(C).addS];exact he
    have hj:leP A j n:=by
      have h1:leP A (A.succ j) (A.succ n):=he ▸ add_ge_right A C k (A.succ j)
      obtain ⟨d,hd⟩:=h1
      rw [succ_add A C] at hd
      exact ⟨d,(C).inj _ _ hd⟩
    have hks:leP A (A.succ k) (A.succ n):=(succ_le_lt A C _ _).mpr hk
    have hss:leP A (A.succ n) (A.succ (A.succ n)):=lt_le A _ _ (lt_self_succ A C _)
    have f0:=resetFr k (A.succ j) (le_trans A C _ _ _ (lt_le A _ _ hk) hss) he
    have f1:=resetFr (A.succ k) j (le_trans A C _ _ _ hks hss) he'
    have f1':RowFrame3021 A P q b n T x W (sc M (A.add S k)) j (num M 3) A.zero A.zero:=by
      rw [shiftedSucc2989 A P];exact f1
    exact resetLeft3061 A P n T x (A.add S k) j W F hn hj hrank f0 f1'
  · have f0:=resetFr (A.succ n) A.zero (lt_le A _ _ (lt_self_succ A C _)) ((C).add0 _)
    have f1':RowFrame3021 A P q b n T x W (sc M (A.add S (A.succ n))) (oneA A) (num M (base 0)) A.zero A.zero:=by
      rw [shiftedSucc2989 A P];exact fparser
    exact resetExit3061 A P n T x (A.add S (A.succ n)) W F hn hrank f0 f1'

#print axioms preludeDynamics3085
end ATG.PAResearch.L2781
