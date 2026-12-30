import FeasibleLowerBounds.OliveiraSentence
import SharedSupport2665

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)

namespace R2665

/-- Seven actual object words: height marker, width marker, gate operation
tags, left/right wire table, left/right source numeric banks. -/
abbrev Seven : List Sort2 := [.str,.str,.str,.str,.str,.str,.str]
def hTerm : LFPNumTerm Seven := .len (.svar .here)
def vTerm : LFPNumTerm Seven := .len (.svar (.there .here))
def fTerm : LFPStrTerm Seven := .svar (.there (.there .here))
def lTerm : LFPStrTerm Seven := .svar (.there (.there (.there .here)))
def rTerm : LFPStrTerm Seven := .svar (.there (.there (.there (.there .here))))
def xTerm : LFPStrTerm Seven := .svar (.there (.there (.there (.there (.there .here)))))
def yTerm : LFPStrTerm Seven := .svar (.there (.there (.there (.there (.there (.there .here))))))

def arithTrace : LFPStrTerm Seven :=
  Fold.term arithOps hTerm vTerm fTerm lTerm rTerm xTerm yTerm Sub.empty

def flagLeft : LFPStrTerm Seven := flagsTerm vTerm (.add hTerm .one) xTerm
def flagRight : LFPStrTerm Seven := flagsTerm vTerm hTerm yTerm
def signalTrace : LFPStrTerm Seven :=
  Signal.term hTerm fTerm lTerm rTerm flagLeft flagRight

def arithOutput : LFPStrTerm Seven :=
  Wire.portTerm hTerm vTerm lTerm xTerm arithTrace hTerm

def boolOutput : LFPStrTerm Seven :=
  Wire.portTerm hTerm .one lTerm flagLeft signalTrace hTerm

def isPos : OpenFormula Seven := .not (.eqNum vTerm .zero)
def aSupport : OpenFormula Seven := .not (.eqNum (.len arithOutput) .zero)
def bSupport : OpenFormula Seven := .bit boolOutput .zero
def sameSupport : OpenFormula Seven :=
  .imp isPos (.and (.imp aSupport bSupport) (.imp bSupport aSupport))

variable (M : VPVModel.{0}) (ρ : Context M Seven)
def net : Net M := ⟨hTerm.eval M.toLFPInterp ρ,fTerm.eval M.toLFPInterp ρ,
    lTerm.eval M.toLFPInterp ρ,rTerm.eval M.toLFPInterp ρ⟩

theorem arithTrace_spec : arithTrace.eval M.toLFPInterp ρ =
    arithRun M (net M ρ) (vTerm.eval M.toLFPInterp ρ) (xTerm.eval M.toLFPInterp ρ) (yTerm.eval M.toLFPInterp ρ) := by
  unfold arithTrace arithRun net
  exact Fold.term_spec _ _ _ _ _ _ _ _ _ _ _ (Sub.empty_match M ρ)

theorem flagLeft_spec : flagLeft.eval M.toLFPInterp ρ =
    flags M (vTerm.eval M.toLFPInterp ρ) (M.add (net M ρ).H M.one) (xTerm.eval M.toLFPInterp ρ) := by
  unfold flagLeft net
  rw [flagsTerm_spec]
  rfl

theorem flagRight_spec : flagRight.eval M.toLFPInterp ρ =
    flags M (vTerm.eval M.toLFPInterp ρ) (net M ρ).H (yTerm.eval M.toLFPInterp ρ) := by
  unfold flagRight net
  rw [flagsTerm_spec]

theorem boolTrace_spec : signalTrace.eval M.toLFPInterp ρ =
    Signal.run M (net M ρ)
      (flags M (vTerm.eval M.toLFPInterp ρ) (M.add (net M ρ).H M.one) (xTerm.eval M.toLFPInterp ρ))
      (flags M (vTerm.eval M.toLFPInterp ρ) (net M ρ).H (yTerm.eval M.toLFPInterp ρ)) := by
  unfold signalTrace
  rw [Signal.term_spec,flagLeft_spec,flagRight_spec]
  rfl

theorem a_spec : arithOutput.eval M.toLFPInterp ρ =
    (net M ρ).out (vTerm.eval M.toLFPInterp ρ) (xTerm.eval M.toLFPInterp ρ)
      (arithRun M (net M ρ) (vTerm.eval M.toLFPInterp ρ) (xTerm.eval M.toLFPInterp ρ) (yTerm.eval M.toLFPInterp ρ)) := by
  rw [arithOutput,Wire.port_spec,arithTrace_spec]
  rfl

theorem b_spec : Signal.on M (boolOutput.eval M.toLFPInterp ρ) ↔
    Signal.accept M (net M ρ)
      (flags M (vTerm.eval M.toLFPInterp ρ) (M.add (net M ρ).H M.one) (xTerm.eval M.toLFPInterp ρ))
      (flags M (vTerm.eval M.toLFPInterp ρ) (net M ρ).H (yTerm.eval M.toLFPInterp ρ)) := by
  rw [boolOutput,Wire.port_spec,flagLeft_spec,boolTrace_spec]
  rfl

theorem internal_correct : sameSupport.Realize M.toLFPInterp ρ := by
  intro hv
  have hp := projected_output M (net M ρ) (vTerm.eval M.toLFPInterp ρ) (xTerm.eval M.toLFPInterp ρ) (yTerm.eval M.toLFPInterp ρ) hv
  have ha : aSupport.Realize M.toLFPInterp ρ ↔
      M.len ((net M ρ).out (vTerm.eval M.toLFPInterp ρ) (xTerm.eval M.toLFPInterp ρ)
      (arithRun M (net M ρ) (vTerm.eval M.toLFPInterp ρ) (xTerm.eval M.toLFPInterp ρ) (yTerm.eval M.toLFPInterp ρ))) ≠ M.zero := by
    simp only [aSupport,OpenFormula.Realize,LFPNumTerm.eval,a_spec]
  have hb : bSupport.Realize M.toLFPInterp ρ ↔ _ := b_spec M ρ
  exact ⟨fun h => hb.mpr (hp.mpr (ha.mp h)),fun h => ha.mpr (hp.mp (hb.mp h))⟩

def literalSentence : L.Sentence := close (atom sameSupport)

/-- Literal finite first-order PV₁ derivation for arbitrary variable-size
shared DAGs, clipped unary numeric evaluation versus Boolean support. -/
theorem object_correct : Bound literalSentence := by
  apply finish
  apply FeasibleLowerBounds.FirstOrderProof.complete
  apply Theory.models_sentence_iff.mpr
  intro A
  rw [literalSentence,close_iff]
  intro u
  obtain ⟨η,rfl⟩ := Erase.strings (reduct A).words (Γ := Seven) (by simp [Seven]) u
  exact (atom_iff sameSupport A η).mpr (internal_correct (reduct A).internal η)

#print axioms arithTrace_spec
#print axioms flagLeft_spec
#print axioms flagRight_spec
#print axioms boolTrace_spec
#print axioms a_spec
#print axioms b_spec
#print axioms internal_correct
#print axioms object_correct

end R2665
