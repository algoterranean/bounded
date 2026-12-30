import PrefixBoard2689

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FirstOrder FirstOrder.Language

namespace R2689
variable {Γ : List Sort2}
variable (M : VPVModel.{0})

/-- Prefix width marker and original nine raw leaf-board words. -/
abbrev Ten : List Sort2 := .str :: Inputs.Args
abbrev Eleven : List Sort2 := .str :: Ten
def pSh : Sub Inputs.Args Ten := Sub.lift (fun i => .there i)
def qSh : Sub Inputs.Args Eleven := Sub.lift (fun i => .there (.there i))
def pM : LFPNumTerm Ten := .len (.svar .here)
def pN : LFPNumTerm Ten := pSh.natT Inputs.width
def pH : LFPNumTerm Ten := pSh.natT Inputs.desc.H
def pValid : OpenFormula Ten := pSh.propT (Inputs.desc.valid Inputs.width)

def prefixPremise (ℓ K : ℕ) : OpenFormula Ten :=
  .and (.leNum (Estimate.literal K) pM)
    (.and (.leNum pM pN) (.and pValid (.leNum pH (Descent.powTerm pM ℓ))))

def qM : LFPNumTerm Eleven := .len (.svar (.there .here))
def qN : LFPNumTerm Eleven := qSh.natT Inputs.width
def qG : LFPStrTerm Eleven := .svar .here
def qPad := padTerm qM qN qG
def qDesc : Description Eleven :=
  ⟨qSh.natT Inputs.desc.H,qSh.strT Inputs.tag,qSh.strT Inputs.left,qSh.strT Inputs.right,
    qSh.strT Inputs.firstOn,qSh.strT Inputs.firstSet,qSh.strT Inputs.secondOn,qSh.strT Inputs.secondSet⟩

def eqTest (p q : OpenFormula Γ) : OpenFormula Γ := .and (.imp p q) (.imp q p)
theorem eqTest_iff (p q : OpenFormula Γ) (ρ : Context M Γ) :
    (eqTest p q).Realize M.toLFPInterp ρ ↔ (p.Realize M.toLFPInterp ρ ↔ q.Realize M.toLFPInterp ρ) :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

def prefixMismatch (k : ℕ) : OpenFormula Eleven :=
  .and (Graph.simpleTest qM qG)
    (.and (Graph.simpleTest qN qPad)
       (.not (eqTest (qDesc.yes qN qPad) (Graph.test k qN qPad))))

def prefixSentence (ℓ k N : ℕ) := lower (prefixPremise ℓ N) (prefixMismatch k)

variable (η : Context M Inputs.Args) (P G : M.Str)
local notation "E" => M.toLFPInterp
local notation "ηp" => ScopedEnv.cons P η
local notation "ηq" => ScopedEnv.cons G (ScopedEnv.cons P η)
local notation "b" => Inputs.desc.read M η
local notation "n" => Inputs.width.eval E η

theorem prefixPremise_iff (ℓ N : ℕ) : (prefixPremise ℓ N).Realize E ηp ↔
    M.le (Small.num M N) (M.len P) ∧ M.le (M.len P) n ∧ (b).valid n ∧
      M.le (b).D.H (Descent.pow M (M.len P) ℓ) := by
  have h : pSh.Matches E ηp η := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [prefixPremise,OpenFormula.Realize,Estimate.literal_spec,Descent.powTerm_spec,pValid,pN,pM,pH,
    h.evalN,h.realize,Description.valid_spec]
  rfl

theorem prefixMismatch_iff (k : ℕ) : (prefixMismatch k).Realize E ηq ↔
    Graph.simple M (M.len P) G ∧ Graph.simple M n (pad M (M.len P) n G) ∧
      ¬ ((b).yes n (pad M (M.len P) n G) ↔ Graph.has M n (pad M (M.len P) n G) k) := by
  simp only [prefixMismatch,OpenFormula.Realize,Graph.simpleTest_iff,eqTest_iff,Description.yes_spec,
    Graph.test_spec,qPad,padTerm_spec]
  rfl

/-- Literal PV₁ proof: for every exterior fixed degree ℓ, a small original
leaf board has a clique mismatch on a padded graph, whose suffix vertices
are all isolated. All tests incident to suffix vertices return false. -/
theorem prefix_proof (ℓ : ℕ) : ∃ N, Bound (prefixSentence ℓ (max 2 ℓ+1) N) := by
  obtain ⟨N,h⟩ := prefix_lower ℓ
  refine ⟨N,finish (derive _ _ (by simp [Ten,Inputs.Args]) ?_)⟩
  intro B ρ hp
  let P : B.Str := ρ .here
  let ξ : Context B Inputs.Args := ⟨fun i => ρ (.there i)⟩
  have hr : ρ = (ScopedEnv.cons (D := SortCarrier B.Num B.Str) (i := .str) P ξ : Context B Ten) := by
    ext s i
    cases i <;> rfl
  rw [hr] at hp ⊢
  obtain ⟨hn,hm,hv,hs⟩ := (prefixPremise_iff B ξ P ℓ N).mp hp
  obtain ⟨G,hG⟩ := h B _ _ _ hn hm hv hs
  exact ⟨G,(prefixMismatch_iff B ξ P G _).mpr hG⟩

#print axioms prefixPremise_iff
#print axioms prefixMismatch_iff
#print axioms prefix_proof
end R2689
