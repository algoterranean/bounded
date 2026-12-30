import PrefixPad2689

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FirstOrder FirstOrder.Language
namespace R2689
open Link Simulation
variable {Γ : List Sort2}
variable (M : VPVModel.{0})

def witnessTest (k : ℕ) (W : LFPNumTerm Γ) (G S : LFPStrTerm Γ) : OpenFormula Γ :=
  (Sub.pushS S (Sub.pushN W (Sub.pushS G Sub.empty))).propT (Graph.target k)

theorem witnessTest_spec (k : ℕ) (W : LFPNumTerm Γ) (G S : LFPStrTerm Γ) (ρ : Context M Γ) :
    (witnessTest k W G S).Realize M.toLFPInterp ρ ↔
      M.le (M.len (S.eval M.toLFPInterp ρ)) (W.eval M.toLFPInterp ρ) ∧
      Count.total M (S.eval M.toLFPInterp ρ) (W.eval M.toLFPInterp ρ) = Small.num M k ∧
      clique M (W.eval M.toLFPInterp ρ) (G.eval M.toLFPInterp ρ) (S.eval M.toLFPInterp ρ) := by
  let he := (((Sub.empty_match M ρ).pushS G).pushN W).pushS S
  rw [witnessTest,he.realize]
  exact Graph.target_iff M _ _ k _

abbrev Four : List Sort2 := [.str,.str,.str,.str]
def wm : LFPNumTerm Four := .len (.svar .here)
def wn : LFPNumTerm Four := .len (.svar (.there .here))
def wg : LFPStrTerm Four := .svar (.there (.there .here))
def ws : LFPStrTerm Four := .svar (.there (.there (.there .here)))
def wp := padTerm wm wn wg
def smallWitness (k : ℕ) := witnessTest k wm wg ws
def largeWitness (k : ℕ) := witnessTest k wn wp ws

def witnessFormula (k : ℕ) : OpenFormula Four :=
  .imp (.leNum wm wn) (.and (.imp (smallWitness k) (largeWitness k))
    (.imp (largeWitness k) (smallWitness k)))

theorem witness_realize (k : ℕ) (hk : 2 ≤ k) (ρ : Context M Four) :
    (witnessFormula k).Realize M.toLFPInterp ρ := by
  intro h
  have he := witness_pad M (wm.eval M.toLFPInterp ρ) (wn.eval M.toLFPInterp ρ)
    (wg.eval M.toLFPInterp ρ) (ws.eval M.toLFPInterp ρ) k hk h
  have h1 : (smallWitness k).Realize M.toLFPInterp ρ ↔ _ := witnessTest_spec M k wm wg ws ρ
  have h2 : (largeWitness k).Realize M.toLFPInterp ρ ↔ _ := witnessTest_spec M k wn wp ws ρ
  unfold wp at h2
  rw [padTerm_spec] at h2
  exact ⟨fun p => h2.mpr (he.mpr (h1.mp p)),fun p => h1.mpr (he.mp (h2.mp p))⟩

def witnessSentence (k : ℕ) := close (atom (witnessFormula k))

/-- Actual literal statement transports the *same* witness word in both
directions; no witness selection oracle and no new witness bits. -/
theorem witness_object (k : ℕ) (hk : 2 ≤ k) : Bound (witnessSentence k) := by
  apply finish
  apply FeasibleLowerBounds.FirstOrderProof.complete
  apply Theory.models_sentence_iff.mpr
  intro A
  rw [witnessSentence,close_iff]
  intro u
  obtain ⟨η,rfl⟩ := Erase.strings (reduct A).words (Γ := Four) (by simp [Four]) u
  exact (atom_iff (witnessFormula k) A η).mpr (witness_realize (reduct A).internal k hk η)

#print axioms witnessTest_spec
#print axioms witness_realize
#print axioms witness_object
end R2689
