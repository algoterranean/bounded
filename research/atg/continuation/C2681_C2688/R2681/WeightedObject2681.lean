import WeightedSupport2681

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FeasibleLowerBounds.Internal.Restriction
open FirstOrder FirstOrder.Language
namespace R2681
open R2665 R2673

/-- Two arbitrary coefficient banks, then actual cap marker and original
nine input words. Graph is the separate existential at the next context. -/
abbrev Twelve : List Sort2 := .str :: .str :: TenArgs
abbrev Thirteen : List Sort2 := .str :: Twelve

def pSh : Sub TenArgs Twelve := Sub.lift (fun i => .there (.there i))
def qSh : Sub Inputs.Args Thirteen := Sub.lift (fun i => .there (.there (.there (.there i))))

def pCap : LFPNumTerm Twelve := .len (.svar (.there (.there .here)))
def pH : LFPNumTerm Twelve := pSh.natT (shiftP.natT Inputs.desc.H)
def pL : LFPStrTerm Twelve := .svar .here
def pR : LFPStrTerm Twelve := .svar (.there .here)

def weightPremise (ℓ N : ℕ) : OpenFormula Twelve :=
  .and (pSh.propT (R2673.premise ℓ N))
    (.and (goodBank pCap (.add pH .one) pL) (goodBank pCap pH pR))

def qCap : LFPNumTerm Thirteen := .len (.svar (.there (.there (.there .here))))
def qL : LFPStrTerm Thirteen := .svar (.there .here)
def qR : LFPStrTerm Thirteen := .svar (.there (.there .here))
def qN : LFPNumTerm Thirteen := qSh.natT Inputs.width
def qG : LFPStrTerm Thirteen := .svar .here

def qDesc : Description Thirteen :=
  ⟨qSh.natT Inputs.desc.H,qSh.strT Inputs.tag,qSh.strT Inputs.left,qSh.strT Inputs.right,
    qSh.strT Inputs.firstOn,qSh.strT Inputs.firstSet,qSh.strT Inputs.secondOn,qSh.strT Inputs.secondSet⟩

def qFirst := Source.bitsTerm qN (.add qDesc.H .one) qDesc.leftOn qDesc.leftSet qG
def qSecond := Source.bitsTerm qN qDesc.H qDesc.rightOn qDesc.rightSet qG

def qLeft := maskTerm qCap (.add qDesc.H .one) qFirst qL
def qRight := maskTerm qCap qDesc.H qSecond qR
def qTrace := Fold.term arithOps qDesc.H qCap qDesc.tag qDesc.L qDesc.R qLeft qRight Sub.empty
def qOutput := Wire.portTerm qDesc.H qCap qDesc.L qLeft qTrace qDesc.H
def weightedYes : OpenFormula Thirteen := .not (.eqNum (.len qOutput) .zero)

def weightMismatch (k : ℕ) : OpenFormula Thirteen :=
  .and (Graph.simpleTest qN qG) (.not (Flip.eqv weightedYes (Graph.test k qN qG)))

def weightedSentence (ℓ k N : ℕ) := lower (weightPremise ℓ N) (weightMismatch k)

variable (M : VPVModel.{0}) (G L R : M.Str) (η : Context M Inputs.Args) (C : M.Str)
local notation "E" => M.toLFPInterp
local notation "η0" => ScopedEnv.cons C η
local notation "ηp" => ScopedEnv.cons L (ScopedEnv.cons R η0)
local notation "ηq" => ScopedEnv.cons G (ScopedEnv.cons L (ScopedEnv.cons R η0))
local notation "b" => Inputs.desc.read M η
local notation "n" => Inputs.width.eval E η

theorem weightPremise_iff (ℓ N : ℕ) : (weightPremise ℓ N).Realize E ηp ↔
    (M.len C ≠ M.zero ∧ M.le (Small.num M N) n ∧ (b).valid n ∧ M.le (b).D.H (Descent.pow M n ℓ))
      ∧ positiveBank M b (M.len C) L R := by
  have h : pSh.Matches E ηp η0 := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [weightPremise,OpenFormula.Realize,goodBank_spec]
  exact and_congr ((h.realize _).trans (R2673.premise_iff M η C ℓ N)) Iff.rfl

theorem qFirst_spec : qFirst.eval E ηq = leftBool M b n G := by
  rw [qFirst,Source.bits_spec]
  rfl

theorem qSecond_spec : qSecond.eval E ηq = rightBool M b n G := by
  rw [qSecond,Source.bits_spec]
  rfl

theorem qLeft_spec : qLeft.eval E ηq = leftWeighted M b n (M.len C) L G := by
  rw [qLeft,maskTerm_spec,qFirst_spec]
  rfl

theorem qRight_spec : qRight.eval E ηq = rightWeighted M b n (M.len C) R G := by
  rw [qRight,maskTerm_spec,qSecond_spec]
  rfl

theorem qTrace_spec : qTrace.eval E ηq =
    arithRun M (b).D (M.len C) (leftWeighted M b n (M.len C) L G) (rightWeighted M b n (M.len C) R G) := by
  unfold qTrace arithRun
  rw [Fold.term_spec _ _ _ _ _ _ _ _ _ _ _ (Sub.empty_match M (show Context M Thirteen from ηq)),qLeft_spec,qRight_spec]
  rfl

theorem weightedYes_spec : weightedYes.Realize E ηq ↔ weightedArith M b n (M.len C) L R G := by
  simp only [weightedYes,OpenFormula.Realize,LFPNumTerm.eval,qOutput,Wire.port_spec,qLeft_spec,qTrace_spec]
  rfl

theorem weightMismatch_iff (k : ℕ) : (weightMismatch k).Realize E ηq ↔
    Graph.simple M n G ∧ ¬(weightedArith M b n (M.len C) L R G ↔ Graph.has M n G k) := by
  simp only [weightMismatch,OpenFormula.Realize,Graph.simpleTest_iff,Flip.eqv_iff,weightedYes_spec,Graph.test_spec]
  rfl

/-- Same polynomial gate exponent, with arbitrary declared positive bounded
source values. The actual source-mask and bank-validity tests are part of the
literal sentence, not hypotheses hidden in an external proof. -/
theorem weighted_proof (ℓ : ℕ) : ∃ N : ℕ, Bound (weightedSentence ℓ (max 2 ℓ+1) N) := by
  obtain ⟨N,h⟩ := weighted_lower ℓ
  refine ⟨N,finish (derive _ _ (by simp [Twelve,TenArgs,Inputs.Args]) ?_)⟩
  intro B ρ hp
  let L : B.Str := ρ .here
  let R : B.Str := ρ (.there .here)
  let cap : B.Str := ρ (.there (.there .here))
  let ξ : Context B Inputs.Args := ⟨fun i => ρ (.there (.there (.there i)))⟩
  have hr : ρ = (ScopedEnv.cons (D := SortCarrier B.Num B.Str) (i := .str) L
    (ScopedEnv.cons (D := SortCarrier B.Num B.Str) (i := .str) R
    (ScopedEnv.cons (D := SortCarrier B.Num B.Str) (i := .str) cap ξ)) : Context B Twelve) := by
    ext s i
    cases i with
    | here => rfl
    | there i =>
      cases i with
      | here => rfl
      | there i => cases i <;> rfl
  rw [hr] at hp ⊢
  obtain ⟨⟨hc,hn,hv,hs⟩,hc'⟩ := (weightPremise_iff B L R ξ cap ℓ N).mp hp
  obtain ⟨G,hG⟩ := h B _ _ _ L R hc hc' hn hv hs
  exact ⟨G,(weightMismatch_iff B G L R ξ cap _).mpr hG⟩

#print axioms weightPremise_iff
#print axioms weightedYes_spec
#print axioms weightMismatch_iff
#print axioms weighted_proof
end R2681
