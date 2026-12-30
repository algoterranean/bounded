import SpliceInit3053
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
theorem fusedInit3053(n T F:A.α)
    (hfinal:leP A (A.add (A.succ (A.succ n)) (A.succ n)) T):
    let R:=A.succ (A.succ n)
    ∃W x,(M).length x=A.succ n∧(∀j,ltP A j n→¬(M).bit j x)∧
      Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (dynInitial .decision 0)∧
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
      (∀j,ltP A j n→Eval M (stepEnvI M q b n T (A.succ j) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
      Eval M (stepEnvI M q b n T (A.succ n) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
      (∀k,ltP A k n→Eval M (stepEnvI M q b n T (A.add R k) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0))∧
      Eval M (stepEnvI M q b n T (A.add R n) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
      RowFrame3021 A P q b n T x W (A.add R (A.succ n)) (A.succ n) (num M 3) A.zero A.zero:=by
  dsimp only
  let R:=A.succ (A.succ n)
  have hR:leP A R T:=le_trans A C _ _ _ (add_ge_left A _ _) hfinal
  have hN:leP A (A.succ n) T:=le_trans A C _ _ _ (add_ge_right A C _ _) hfinal
  have hn:leP A n T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hN
  have hns:leP A n (A.succ n):=lt_le A _ _ (lt_self_succ A C _)
  obtain ⟨x,hx,hbits⟩:=zeroAssignment3053 A P n
  obtain ⟨W0,_,_,hr0,_,f00,fscan⟩:=initScanGrid3053 A P n T F
  obtain ⟨W1,_,_,_,hrew,hexit⟩:=rewindGrid3037 A P n T x (A.succ n) R n
  obtain ⟨W,_,hstatic,hrank,hpre,hpost⟩:=spliceInitRewind3053 A P n T R W0 W1 hr0
  have f0:ScanFrame3053 A P n T A.zero A.zero A.zero A.zero A.zero W:=
    hpre _ _ _ _ _ (zero_le A C _) (succ_pos A C _) f00
  have fs(j:A.α)(hj:leP A j n):ScanFrame3053 A P n T (A.succ j) j (A.succ j) (oneA A) (A.succ j) W:=by
    have hjs:leP A (A.succ j) (A.succ n):=by
      obtain ⟨u,hu⟩:=hj;exact ⟨u,by rw [succ_add A C,hu]⟩
    exact hpre _ _ _ _ _ (le_trans A C _ _ _ hjs hN) ((lt_succ_le A C _ _).mpr hjs)
      (fscan j hj (le_trans A C _ _ _ hjs hN))
  have hrows(k:A.α)(hk:leP A k (A.succ n)):leP A (A.add R k) T:=
    le_trans A C _ _ _ (add_mono_left A C _ _ R hk) hfinal
  have fr(k p:A.α)(hk:leP A k (A.succ n))(he:A.add k p=n):
      RowFrame3021 A P q b n T x W (A.add R k) (A.succ n) (num M 2) p A.zero:=
    hpost _ _ _ _ _ _ (hrows k hk) (add_ge_left A _ _) (hrew k p (hrows k hk) he)
  have ft:RowFrame3021 A P q b n T x W (A.add R (A.succ n)) (A.succ n) (num M 3) A.zero A.zero:=
    hpost _ _ _ _ _ _ hfinal (add_ge_left A _ _) (hexit (A.succ n) hfinal (lt_self_succ A C _))
  refine ⟨W,x,hx,hbits,hstatic,?_,?_,?_,?_,?_,?_,ft⟩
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
    have f0:=fr k (A.succ j) (le_trans A C _ _ _ (lt_le A _ _ hk) hns) he
    have f1:=fr (A.succ k) j (le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hk) hns) he'
    have f1':RowFrame3021 A P q b n T x W (sc M (A.add R k)) (A.succ n) (num M 2) j A.zero:=by
      rw [shiftedSucc2989 A P];exact f1
    exact rewindLeft3037 A P n T x (A.succ n) (A.add R k) j W F hn (le_refl A C _) hj hp hrank f0 f1'
  · have f0:=fr n A.zero hns ((C).add0 n)
    have f1':RowFrame3021 A P q b n T x W (sc M (A.add R n)) (A.succ n) (num M 3) A.zero A.zero:=by
      rw [shiftedSucc2989 A P];exact ft
    exact rewindExit3037 A P n T x (A.succ n) (A.add R n) W F hn (le_refl A C _) hrank f0 f1'

#print axioms fusedInit3053
end ATG.PAResearch.L2781
