import SwapGraph2697
import PrefixWitness2689

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FirstOrder FirstOrder.Language
namespace R2697
open Link Simulation R2689

abbrev Five : List Sort2 := [.str,.str,.str,.str,.str]
def vn : LFPNumTerm Five := .len (.svar .here)
def va : LFPNumTerm Five := .len (.svar (.there .here))
def vb : LFPNumTerm Five := .len (.svar (.there (.there .here)))
def vg : LFPStrTerm Five := .svar (.there (.there (.there .here)))
def vs : LFPStrTerm Five := .svar (.there (.there (.there (.there .here))))
def transG := swapGraphTerm vn va vb vg
def transS := swapSetTerm vn va vb vs

def validSwap : OpenFormula Five :=
  .and (.and (.leNum va vn) (.not (.eqNum va vn)))
    (.and (.and (.leNum vb vn) (.not (.eqNum vb vn))) (.leNum (.len vs) vn))

def oldWitness (k : ℕ) := witnessTest k vn vg vs
def newWitness (k : ℕ) := witnessTest k vn transG transS

def swapFormula (k : ℕ) : OpenFormula Five :=
  .imp validSwap (.and (.imp (oldWitness k) (newWitness k))
    (.imp (newWitness k) (oldWitness k)))

variable (M : VPVModel.{0}) (ρ : Context M Five)
local notation "E" => M.toLFPInterp

theorem oldWitness_spec (k : ℕ) : (oldWitness k).Realize E ρ ↔
    M.le (M.len (vs.eval E ρ)) (vn.eval E ρ) ∧
    Count.total M (vs.eval E ρ) (vn.eval E ρ) = Small.num M k ∧
    clique M (vn.eval E ρ) (vg.eval E ρ) (vs.eval E ρ) :=
  witnessTest_spec M _ _ _ _ _

theorem newWitness_spec (k : ℕ) : (newWitness k).Realize E ρ ↔
    M.le (M.len (swapSet M (vn.eval E ρ) (va.eval E ρ) (vb.eval E ρ) (vs.eval E ρ))) (vn.eval E ρ) ∧
    Count.total M (swapSet M (vn.eval E ρ) (va.eval E ρ) (vb.eval E ρ) (vs.eval E ρ)) (vn.eval E ρ) = Small.num M k ∧
    clique M (vn.eval E ρ)
      (swapGraph M (vn.eval E ρ) (va.eval E ρ) (vb.eval E ρ) (vg.eval E ρ))
      (swapSet M (vn.eval E ρ) (va.eval E ρ) (vb.eval E ρ) (vs.eval E ρ)) := by
  unfold newWitness transG transS
  rw [witnessTest_spec,swapSetTerm_spec,swapGraphTerm_spec]

theorem swap_realize (k : ℕ) : (swapFormula k).Realize E ρ := by
  rintro ⟨ha,hb,hS⟩
  have h1 : M.lt (va.eval E ρ) (vn.eval E ρ) := ha
  have h2 : M.lt (vb.eval E ρ) (vn.eval E ρ) := hb
  have h3 : M.le (M.len (vs.eval E ρ)) (vn.eval E ρ) := hS
  have hcnt := swap_count M _ _ _ (vs.eval E ρ) h1 h2
  have hcl := clique_swap M _ _ _ (vg.eval E ρ) (vs.eval E ρ) h1 h2
  constructor
  · intro h
    obtain ⟨_,hc,hh⟩ := (oldWitness_spec M ρ k).mp h
    exact (newWitness_spec M ρ k).mpr ⟨swap_set_len M _ _ _ _,hcnt.trans hc,hcl.mpr hh⟩
  · intro h
    obtain ⟨_,hc,hh⟩ := (newWitness_spec M ρ k).mp h
    exact (oldWitness_spec M ρ k).mpr ⟨h3,hcnt.symm.trans hc,hcl.mp hh⟩

def swapWitnessSentence (k : ℕ) := close (atom (swapFormula k))
theorem swap_witness_object (k : ℕ) : Bound (swapWitnessSentence k) := by
  apply finish
  apply FeasibleLowerBounds.FirstOrderProof.complete
  apply Theory.models_sentence_iff.mpr
  intro A
  rw [swapWitnessSentence,close_iff]
  intro u
  obtain ⟨η,rfl⟩ := Erase.strings (reduct A).words (Γ := Five) (by simp [Five]) u
  exact (atom_iff (swapFormula k) A η).mpr (swap_realize (reduct A).internal η k)

#print axioms oldWitness_spec
#print axioms newWitness_spec
#print axioms swap_realize
#print axioms swap_witness_object
end R2697
