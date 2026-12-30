import ReadyInitGrammar3173
import Freeze3029
import DynamicSplice3149
import DynamicReset3149
import PrefixJoin3149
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

-- Extend the actual terminal row through the common horizon using
-- original native freeze. This is NOT firstRecord at the larger T.
include P in
theorem freezeTerminal3173(n T x Z h head cursor W0 F:A.α)(s:Nat)
    (hs:66≤s)(hs':s≤67)(hh:ltP A h (A.add n (num M 2)))(hp:leP A head T)
    (hZ:ltP A A.zero Z)(hZT:leP A Z T)
    (hr0:∀j:Nat,j<476→((M).bit (num M j) W0↔nativeRankMarked2981.getD j false=true))
    (hi:Init3173 A P W0 n T F)
    (hpre:PrefixSteps3149 A P n T Z W0 F)
    (hend:RowFrame3021 A P q b n T x W0 Z h (num M s) head cursor):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      Init3173 A P W n T F∧PrefixSteps3149 A P n T T W F∧
      (∀i,leP A i T→ltP A i Z→RowAgree3149 A P n T i W0 W)∧
      ∀i,leP A Z i→leP A i T→RowFrame3021 A P q b n T x W i h (num M s) head cursor:=by
  obtain ⟨W1,_,_,hr1,_,htail⟩:=pieceGrid3021 A P n T x h A.zero A.zero x cursor head (num M s)
  have frame(i:A.α)(hti:leP A i T)(hzi:ltP A A.zero i):
      RowFrame3021 A P q b n T x W1 i h (num M s) head cursor:=by
    have f:=htail i (by rw [zero_add A C];exact hti) hzi
    rw [zero_add A C] at f
    exact f
  have hshared:=sameFrameAgree3149 A P n T x Z h (num M s) head cursor W0 W1 hend (frame Z hZT hZ)
  obtain ⟨W,hst,hrank,hpreA,hpost,hdy,_⟩:=dynamicSplice3149 A P n T Z W0 W1 F hr0 hr1 hshared
  have init:Init3173 A P W n T F:=(initialAgree3165 A P n T W0 W F (hpreA A.zero (zero_le A C _) hZ)).mp hi
  have terminal(i:A.α)(hzi:leP A Z i)(hti:leP A i T):
      RowFrame3021 A P q b n T x W i h (num M s) head cursor:=
    rowFrameTransfer3149 A P n T i x h (num M s) head cursor W1 W (hpost i hti hzi)
      (frame i hti (lt_le_trans A C _ _ _ hZ hzi))
  refine ⟨W,hst,hrank,init,?_,hpreA,terminal⟩
  intro i hit
  by_cases hzi:leP A Z i
  · have hti:leP A i T:=lt_le A _ _ hit
    have hsT:leP A (sc M i) T:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hit
    have hsi:leP A Z (sc M i):=by rw [scEq3005 A P];exact le_trans A C _ _ _ hzi (lt_le A _ _ (lt_self_succ A C _))
    exact freezeFrame3029 A P n T x h i head cursor W F s hs hs' hh hp (terminal i hzi hti) (terminal _ hsi hsT)
  · have hiz:ltP A i Z:=((le_lt_or_eq A C _ _).mp ((le_total A C Z i).resolve_left hzi)).resolve_right (fun he=>hzi (by rw [he];exact le_refl A C _))
    exact (hdy i hit hiz).mp (hpre i hiz)
#print axioms freezeTerminal3173
end ATG.PAResearch.L2781
