import PrefixPad2689

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FirstOrder FirstOrder.Language
namespace R2689
open Link
variable {Γ : List Sort2}
variable (M : VPVModel.{0})

/-- Seven words: prefix/full vertex length markers, graph, path length,
query row width, two literal endpoint banks. Endpoints are word lengths
of paid rows. The query list may have nonstandard length. -/
abbrev Seven : List Sort2 := [.str,.str,.str,.str,.str,.str,.str]
abbrev At := .num :: Seven
def hTerm : LFPNumTerm Seven := .len (.svar (.there (.there (.there .here))))
def iAt : LFPNumTerm At := .var .here
def mAt : LFPNumTerm At := .len (.svar (.there .here))
def nAt : LFPNumTerm At := .len (.svar (.there (.there .here)))
def gAt : LFPStrTerm At := .svar (.there (.there (.there .here)))
def wAt : LFPNumTerm At := .len (.svar (.there (.there (.there (.there (.there .here))))))
def fAt : LFPStrTerm At := .svar (.there (.there (.there (.there (.there (.there .here))))))
def sAt : LFPStrTerm At := .svar (.there (.there (.there (.there (.there (.there (.there .here)))))))
def leftAt : LFPNumTerm At := .len (rowTerm fAt wAt iAt)
def rightAt : LFPNumTerm At := .len (rowTerm sAt wAt iAt)

def ltTest (x y : LFPNumTerm Γ) : OpenFormula Γ :=
  .and (.leNum x y) (.not (.eqNum x y))

def guardAt : OpenFormula At :=
  .and (.and (ltTest leftAt nAt) (ltTest rightAt nAt))
    (.or (.not (ltTest leftAt mAt)) (.not (ltTest rightAt mAt)))

def zeroAt : OpenFormula At :=
  .not (.bit (padTerm mAt nAt gAt) (.add (.mul leftAt nAt) rightAt))

def guardFormula : OpenFormula Seven :=
  .imp (Graph.allBelow hTerm guardAt) (Graph.allBelow hTerm zeroAt)

theorem guardAt_spec (ρ : Context M At) :
    guardAt.Realize M.toLFPInterp ρ ↔
      (M.lt (leftAt.eval M.toLFPInterp ρ) (nAt.eval M.toLFPInterp ρ) ∧
       M.lt (rightAt.eval M.toLFPInterp ρ) (nAt.eval M.toLFPInterp ρ)) ∧
      (¬M.lt (leftAt.eval M.toLFPInterp ρ) (mAt.eval M.toLFPInterp ρ) ∨
       ¬M.lt (rightAt.eval M.toLFPInterp ρ) (mAt.eval M.toLFPInterp ρ)) := Iff.rfl

theorem guard_realize (ρ : Context M Seven) : guardFormula.Realize M.toLFPInterp ρ := by
  rw [guardFormula,OpenFormula.Realize,Graph.allBelow_iff,Graph.allBelow_iff]
  intro h i hi
  let ξ : Context M At := ScopedEnv.cons i ρ
  obtain ⟨⟨hl,hr⟩,ho⟩ := (guardAt_spec M ξ).mp (h i hi)
  change zeroAt.Realize M.toLFPInterp ξ
  simp only [zeroAt,OpenFormula.Realize,LFPNumTerm.eval,padTerm_spec]
  exact pad_outside M _ _ _ hl hr ho

def guardSentence := close (atom guardFormula)

/-- Every represented off-prefix edge-query table has zero replies on
the padded hard-graph domain. The universal statement is literal PV₁
and the bound on path rows can be internal. -/
theorem guard_object : Bound guardSentence := by
  apply finish
  apply FeasibleLowerBounds.FirstOrderProof.complete
  apply Theory.models_sentence_iff.mpr
  intro A
  rw [guardSentence,close_iff]
  intro u
  obtain ⟨η,rfl⟩ := Erase.strings (reduct A).words (Γ := Seven) (by simp [Seven]) u
  exact (atom_iff guardFormula A η).mpr (guard_realize (reduct A).internal η)

#print axioms guardAt_spec
#print axioms guard_realize
#print axioms guard_object
end R2689
