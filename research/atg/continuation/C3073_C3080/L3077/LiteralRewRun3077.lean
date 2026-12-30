import RewindAnyGrid3077
import LiteralRewStep3077
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- One actual shifted rewind segment from any bounded assignment head
-- down to origin and exit state3. Cursor and tape remain fixed.
include P in
theorem literalRewRun3077(n T x h start cut F:A.α)(sat:Bool)
    (hn:leP A n T)(hc:leP A cut n)(hh:leP A h (A.succ n))
    (hrow:leP A (A.add start (A.succ cut)) T):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀k,ltP A k cut→Eval M (stepEnvI M q b n T (A.add start k) A.zero) (stringsI M codeW W F)
        (dynStep .decision (free 4) 0))∧
      Eval M (stepEnvI M q b n T (A.add start cut) A.zero) (stringsI M codeW W F)
        (dynStep .decision (free 4) 0)∧
      RowFrame3021 A P q b n T x W (A.add start (A.succ cut)) h (num M (if sat then 31 else 24)) A.zero A.zero:=by
  obtain ⟨W,_,hstatic,hrank,hframes,htail⟩:=rewindAnyGrid3077 A P n T x h start cut (if sat then 8 else 7) (if sat then 31 else 24)
  have hcut:leP A cut (A.succ cut):=lt_le A _ _ (lt_self_succ A C _)
  have hrows(k:A.α)(hk:leP A k (A.succ cut)):leP A (A.add start k) T:=
    le_trans A C _ _ _ (add_mono_left A C _ _ start hk) hrow
  refine ⟨W,hstatic,?_,?_,htail (A.succ cut) hrow (lt_self_succ A C _)⟩
  · intro k hk
    have hk0:=hk
    obtain ⟨j,he⟩:=hk0
    have he':A.add (A.succ k) j=cut:=by
      rw [succ_add A C,←(C).addS]
      exact he
    have hj:ltP A j n:=lt_le_trans A C _ _ _
      (by
        have h1:leP A (A.succ j) cut:=he ▸ add_ge_right A C k (A.succ j)
        exact (succ_le_lt A C _ _).mp h1) hc
    have hp:leP A (A.succ j) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hj) hn
    have f0:=hframes k (A.succ j) (hrows k (le_trans A C _ _ _ (lt_le A _ _ hk) hcut)) he
    have f1:=hframes (A.succ k) j (hrows _ (le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hk) hcut)) he'
    have f1':RowFrame3021 A P q b n T x W (sc M (A.add start k)) h (num M (if sat then 8 else 7)) j A.zero:=by
      rw [shiftedSucc2989 A P]
      exact f1
    exact literalRewindLeft3077 A P n T x h (A.add start k) j W F sat hn hh hj hp hrank f0 f1'
  · have f0:=hframes cut A.zero (hrows cut hcut) ((C).add0 cut)
    have f1:=htail (A.succ cut) hrow (lt_self_succ A C _)
    have f1':RowFrame3021 A P q b n T x W (sc M (A.add start cut)) h (num M (if sat then 31 else 24)) A.zero A.zero:=by
      rw [shiftedSucc2989 A P]
      exact f1
    exact literalRewindExit3077 A P n T x h (A.add start cut) W F sat hn hh hrank f0 f1'

#print axioms literalRewRun3077
end ATG.PAResearch.L2781
