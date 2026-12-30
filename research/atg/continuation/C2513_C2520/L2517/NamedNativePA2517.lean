import CanonicalPA2517
import LengthUnique2517
import PaperIIBinarySATFinal1071

namespace ATG.PAResearch.L2517
open PNP.Meta.PA
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0
open PaperI.OrdinaryVerifier
open ATG.PaperII.OrdinaryTV0Standard1070
open ATG.PaperII.BinarySharpSAT1071
open PNP.Complexity

-- Literally compile the archived original source, not a replacement SAT encoding.
def PA_TDec : DFormula := arithSentence OrdinaryTDecFormula

theorem actual_canonical_same :
    canonicalModel=stdCanonical := rfl

theorem actual_PA_TDec_standard_iff (ρ : Nat→Nat) :
    PA_TDec.evalE ρ ↔ PeqNP := by
  rw [PA_TDec,arithSentence_exact]
  change Holds stdCanonical (fun _=>stdCanonical.zero) (fun _=>⟨[],Or.inl rfl⟩) OrdinaryTDecFormula ↔ _
  exact standard_old_ordinary_iff _ _

theorem actual_PA_BinaryTDec_standard_iff (ρ : Nat→Nat) :
    PA_TDec.evalE ρ ↔
      ATG.BinaryPVFOL.Holds ATG.BinaryPVFOL.standardStructure Fin.elim0 BinaryTDec := by
  exact (actual_PA_TDec_standard_iff ρ).trans binary_standard_iff.symm

-- Literal old historical terminal formula interpreted on arbitrary arithmetic
-- carriers. This checks the old formula itself, not only standard meaning.
theorem actual_named_native_model
    (A : Arithmetic) (H : A.Base) (B : A.BetaExtend) (I : A.Induction)
    (Q : Half A) (L : LengthLaws A Q) (ρ : A.Env) :
    Arithmetic.feval A ρ PA_TDec ↔
      Holds (wordModel A Q (actualWordGraphs A H B I Q L))
        (fun _=>A.zero) (fun _=>A.zero) OrdinaryTDecFormula := by
  unfold PA_TDec arithSentence
  rw [fullD_model_actual_words A H B I Q L]
  rfl

#print axioms actual_canonical_same
#print axioms actual_PA_TDec_standard_iff
#print axioms actual_PA_BinaryTDec_standard_iff
#print axioms actual_named_native_model
end ATG.PAResearch.L2517
