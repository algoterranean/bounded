import SplicePrelude3061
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
theorem fusedPrelude3061(n T F:A.α)
    (hcomplete:leP A (A.add (A.add (A.succ (A.succ n)) (A.succ n)) (A.succ (A.succ n))) T):
    let R:=A.succ (A.succ n)
    let S:=A.add R (A.succ n)
    ∃W x,(M).length x=A.succ n∧(∀j,ltP A j n→¬(M).bit j x)∧
      Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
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
  obtain ⟨x,hx,hbits⟩:=zeroAssignment3053 A P n
  obtain ⟨W0,_,_,hr0,_,f00,fscan⟩:=initScanGrid3053 A P n T F
  obtain ⟨W1,_,_,_,hrew,hexit⟩:=rewindGrid3037 A P n T x (A.succ n) R n
  obtain ⟨W01,_,_,hr01,hpre1,hpost1⟩:=spliceInitRewind3053 A P n T R W0 W1 hr0
  obtain ⟨W2,_,_,_,hreset,hrtail⟩:=resetGrid3061 A P n T x S (A.succ n)
  obtain ⟨W,_,hstatic,hrank,hpre2,hrew2,hpost2⟩:=splicePrelude3061 A P n T S W01 W2 hr01
  have hRS:leP A R S:=add_ge_left A _ _
  have hpre(i j h s head:A.α)(hi:leP A i T)(hR':ltP A i R)
      (hf:ScanFrame3053 A P n T i j h s head W0):ScanFrame3053 A P n T i j h s head W:=
    hpre2 _ _ _ _ _ hi (lt_le_trans A C _ _ _ hR' hRS) (hpre1 _ _ _ _ _ hi hR' hf)
  have f0:ScanFrame3053 A P n T A.zero A.zero A.zero A.zero A.zero W:=
    hpre _ _ _ _ _ (zero_le A C _) (succ_pos A C _) f00
  have fs(j:A.α)(hj:leP A j n):ScanFrame3053 A P n T (A.succ j) j (A.succ j) (oneA A) (A.succ j) W:=by
    have hjs:leP A (A.succ j) (A.succ n):=by
      obtain ⟨u,hu⟩:=hj;exact ⟨u,by rw [succ_add A C,hu]⟩
    exact hpre _ _ _ _ _ (le_trans A C _ _ _ hjs hN) ((lt_succ_le A C _ _).mpr hjs)
      (fscan j hj (le_trans A C _ _ _ hjs hN))
  have hrows(k:A.α)(hk:leP A k (A.succ n)):leP A (A.add R k) T:=
    le_trans A C _ _ _ (add_mono_left A C _ _ R hk) hfinal
  have fr(k p:A.α)(hk:leP A k n)(he:A.add k p=n):
      RowFrame3021 A P q b n T x W (A.add R k) (A.succ n) (num M 2) p A.zero:=by
    have ht:=hrows k (le_trans A C _ _ _ hk hns)
    have hs:ltP A (A.add R k) S:=add_lt_mono_left A C _ _ R ((lt_succ_le A C _ _).mpr hk)
    exact hrew2 _ _ _ _ _ _ ht hs (hpost1 _ _ _ _ _ _ ht (add_ge_left A _ _) (hrew k p ht he))
  have hsrows(k:A.α)(hk:leP A k (A.succ (A.succ n))):leP A (A.add S k) T:=
    le_trans A C _ _ _ (add_mono_left A C _ _ S hk) hcomplete
  have resetFr(k p:A.α)(hk:leP A k (A.succ (A.succ n)))(he:A.add k p=A.succ n):
      RowFrame3021 A P q b n T x W (A.add S k) p (num M 3) A.zero A.zero:=
    hpost2 _ _ _ _ _ _ (hsrows k hk) (add_ge_left A _ _) (hreset k p (hsrows k hk) he)
  have ft:RowFrame3021 A P q b n T x W S (A.succ n) (num M 3) A.zero A.zero:=by
    have hz:=resetFr A.zero (A.succ n) (zero_le A C _) (zero_add A C _)
    rw [(C).add0] at hz
    exact hz
  have fparser:RowFrame3021 A P q b n T x W (A.add S (A.succ (A.succ n))) (oneA A) (num M (base 0)) A.zero A.zero:=
    hpost2 _ _ _ _ _ _ hcomplete (add_ge_left A _ _) (hrtail (A.succ (A.succ n)) hcomplete (lt_self_succ A C _))
  refine ⟨W,x,hx,hbits,hstatic,?_,?_,?_,?_,?_,?_,?_,?_,fparser⟩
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

#print axioms fusedPrelude3061
end ATG.PAResearch.L2781
