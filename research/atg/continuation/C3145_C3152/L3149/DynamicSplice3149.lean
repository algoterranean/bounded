import StepAgreement3149
import SpliceAgreement3149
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

-- Exact native local transition preservation across the physical
-- bit splice, including the transition into a shared boundary row.
-- RowAgreement is full physical equality, not only selected probes.
include P in
theorem dynamicSplice3149(n T R W0 W1 F:A.α)
    (hrank0:∀j:Nat,j<476→((M).bit (num M j) W0↔nativeRankMarked2981.getD j false=true))
    (hrank1:∀j:Nat,j<476→((M).bit (num M j) W1↔nativeRankMarked2981.getD j false=true))
    (hshared:RowAgree3149 A P n T R W0 W1):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      (∀i,leP A i T→ltP A i R→RowAgree3149 A P n T i W0 W)∧
      (∀i,leP A i T→leP A R i→RowAgree3149 A P n T i W1 W)∧
      (∀i,ltP A i T→ltP A i R→
        (Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W0 F) (dynStep .decision (free 4) 0)↔
         Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)))∧
      (∀i,ltP A i T→leP A R i→
        (Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W1 F) (dynStep .decision (free 4) 0)↔
         Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0))):=by
  obtain ⟨W,_,hst,hrank,hpre,hpost⟩:=spliceAgreement3149 A P n T R W0 W1 hrank0
  have hr0:=rankAgreeFixed3149 A P W0 W hrank0 hrank
  have hr1:=rankAgreeFixed3149 A P W1 W hrank1 hrank
  refine ⟨W,hst,hrank,hpre,hpost,?_,?_⟩
  · intro i hi hR
    have hiT:leP A i T:=lt_le A _ _ hi
    have hsT:leP A (sc M i) T:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hi
    have hsR:leP A (sc M i) R:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hR
    have hnext:RowAgree3149 A P n T (sc M i) W0 W:=by
      rcases (le_lt_or_eq A C _ _).mp hsR with hs|he
      · exact hpre _ hsT hs
      · rw [he] at hsT ⊢
        intro off hoff
        exact (hshared off hoff).trans (hpost R hsT (le_refl A C _) off hoff)
    exact nativeStepAgree3149 A P n T i codeW F W0 W hr0 (hpre _ hiT hR) hnext
  · intro i hi hR
    have hiT:leP A i T:=lt_le A _ _ hi
    have hsT:leP A (sc M i) T:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hi
    have hsR:leP A R (sc M i):=by rw [scEq3005 A P];exact le_trans A C _ _ _ hR (lt_le A _ _ (lt_self_succ A C _))
    exact nativeStepAgree3149 A P n T i codeW F W1 W hr1 (hpost _ hiT hR) (hpost _ hsT hsR)

#print axioms dynamicSplice3149
end ATG.PAResearch.L2781
