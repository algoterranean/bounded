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

-- Actual initialization frames before the parser begins. This record
-- exports all physical frames rather than only dynamic conclusions,
-- making an arbitrary parser tail splice replayable from original rows.
structure PreludeFrames3085(n T x W:A.α):Prop where
  init : ScanFrame3053 A P n T A.zero A.zero A.zero A.zero A.zero W
  scan : ∀j,leP A j n→ScanFrame3053 A P n T (A.succ j) j (A.succ j) (oneA A) (A.succ j) W
  rewind : ∀k p,leP A k n→A.add k p=n→
    RowFrame3021 A P q b n T x W (A.add (A.succ (A.succ n)) k) (A.succ n) (num M 2) p A.zero
  reset : ∀k p,leP A k (A.succ (A.succ n))→A.add k p=A.succ n→
    RowFrame3021 A P q b n T x W (A.add (A.add (A.succ (A.succ n)) (A.succ n)) k) p (num M 3) A.zero A.zero
  finish : RowFrame3021 A P q b n T x W (A.add (A.add (A.succ (A.succ n)) (A.succ n)) (A.succ (A.succ n))) (oneA A) (num M (base 0)) A.zero A.zero

include P in
theorem preludeGrid3085(n T x F:A.α)
    (hcomplete:leP A (A.add (A.add (A.succ (A.succ n)) (A.succ n)) (A.succ (A.succ n))) T):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))∧PreludeFrames3085 A P n T x W:=by
  let R:=A.succ (A.succ n)
  let S:=A.add R (A.succ n)
  have hfinal:leP A S T:=le_trans A C _ _ _ (add_ge_left A _ _) hcomplete
  have hR:leP A R T:=le_trans A C _ _ _ (add_ge_left A _ _) hfinal
  have hN:leP A (A.succ n) T:=le_trans A C _ _ _ (add_ge_right A C _ _) hfinal
  have hn:leP A n T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hN
  have hns:leP A n (A.succ n):=lt_le A _ _ (lt_self_succ A C _)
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
  exact ⟨W,hstatic,hrank,⟨f0,fs,fr,resetFr,fparser⟩⟩

#print axioms preludeGrid3085
end ATG.PAResearch.L2781
