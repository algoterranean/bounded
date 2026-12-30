import FeasibleLowerBounds.OliveiraSentence
import FeasibleLowerBounds.ParityExtraction
import FeasibleLowerBounds.Numerals
import FeasibleLowerBounds.Product

/-! Object-theoretic local support laws. The represented natural-value
arguments are length markers. The proofs work in all VPV models and then
transfer through the exact archived first-order PV₁ reduct. They do not
yet compile arbitrary shared arithmetic DAGs into internal monotone boards. -/

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FeasibleLowerBounds.Internal.Restriction
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
namespace R2657
variable (M : VPVModel.{0})

theorem add_support (x y : M.Num) : M.add x y ≠ M.zero ↔ x ≠ M.zero ∨ y ≠ M.zero := by
  constructor
  · intro h
    by_cases hx : x = M.zero
    · right
      intro hy
      exact h (by rw [hx,hy,M.b3])
    · exact Or.inl hx
  · intro h e
    rcases h with hx|hy
    · apply hx
      have hh := M.b8 x y
      rw [e] at hh
      exact M.b7 _ _ hh (M.b9 _)
    · apply hy
      have hh := M.b8 y x
      rw [addComm M y x,e] at hh
      exact M.b7 _ _ hh (M.b9 _)

theorem mul_support (x y : M.Num) : M.mul x y ≠ M.zero ↔ x ≠ M.zero ∧ y ≠ M.zero := by
  constructor
  · intro h
    constructor
    · intro hx; exact h (by rw [hx,zeroMul])
    · intro hy; exact h (by rw [hy,M.b5])
  · rintro ⟨hx,hy⟩ e
    have hh := mulMonoL M x (one_le M hy)
    rw [mulOne M x,e] at hh
    exact hx (M.b7 _ _ hh (M.b9 _))

abbrev Two : List Sort2 := [.str,.str]
def leftTerm : LFPNumTerm Two := .len (.svar .here)
def rightTerm : LFPNumTerm Two := .len (.svar (.there .here))
def nz (t : LFPNumTerm Two) : OpenFormula Two := .not (.eqNum t .zero)

def addFormula : OpenFormula Two :=
  Flip.eqv (nz (.add leftTerm rightTerm)) (.or (nz leftTerm) (nz rightTerm))

def mulFormula : OpenFormula Two :=
  Flip.eqv (nz (.mul leftTerm rightTerm)) (.and (nz leftTerm) (nz rightTerm))

theorem add_realize (η : Context M Two) : addFormula.Realize M.toLFPInterp η := by
  simp only [addFormula,Flip.eqv_iff,nz,OpenFormula.Realize,LFPNumTerm.eval]
  apply add_support

theorem mul_realize (η : Context M Two) : mulFormula.Realize M.toLFPInterp η := by
  simp only [mulFormula,Flip.eqv_iff,nz,OpenFormula.Realize,LFPNumTerm.eval]
  apply mul_support

def localSupportSentence (p : OpenFormula Two) : L.Sentence := close (atom p)

/-- Transfer this universal open property through every exact Fragment model.
No existential output or supplied certificate is needed. -/
theorem support_derivation (p : OpenFormula Two)
    (h : ∀ B : VPVModel.{0}, ∀ η : Context B Two, p.Realize B.toLFPInterp η) :
    Bound (localSupportSentence p) := by
  apply finish
  apply FeasibleLowerBounds.FirstOrderProof.complete
  apply Theory.models_sentence_iff.mpr
  intro A
  rw [localSupportSentence,close_iff]
  intro u
  obtain ⟨η,rfl⟩ := Erase.strings (reduct A).words (Γ := Two) (by simp [Two]) u
  exact (atom_iff p A η).mpr (h (reduct A).internal η)

theorem add_object : Bound (localSupportSentence addFormula) :=
  support_derivation _ add_realize

theorem mul_object : Bound (localSupportSentence mulFormula) :=
  support_derivation _ mul_realize

/-- Externally fixed finite scalar arithmetic expression over paid
numeric terms. Each chosen term is already available in the object
language. This has no claim about uniform variable-size DAG compilation. -/
inductive Expr : Type where
  | leaf : LFPNumTerm Two → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

def Expr.term : Expr → LFPNumTerm Two
  | .leaf t => t
  | .add e f => .add e.term f.term
  | .mul e f => .mul e.term f.term

def Expr.formula : Expr → OpenFormula Two
  | .leaf t => nz t
  | .add e f => .or e.formula f.formula
  | .mul e f => .and e.formula f.formula

theorem expr_support (η : Context M Two) (e : Expr) :
    e.term.eval M.toLFPInterp η ≠ M.zero ↔ e.formula.Realize M.toLFPInterp η := by
  induction e with
  | leaf t => rfl
  | add t u ht hu =>
    simp only [Expr.term,Expr.formula,LFPNumTerm.eval,OpenFormula.Realize,add_support,ht,hu]
  | mul t u ht hu =>
    simp only [Expr.term,Expr.formula,LFPNumTerm.eval,OpenFormula.Realize,mul_support,ht,hu]

def Expr.correctness (e : Expr) : OpenFormula Two :=
  Flip.eqv (nz e.term) e.formula

theorem expr_object (e : Expr) : Bound (localSupportSentence e.correctness) := by
  apply support_derivation
  intro B η
  rw [Expr.correctness,Flip.eqv_iff]
  exact expr_support B η e

#print axioms expr_support
#print axioms expr_object
#print axioms add_support
#print axioms mul_support
#print axioms add_realize
#print axioms mul_realize
#print axioms support_derivation
#print axioms add_object
#print axioms mul_object

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``add_support, ``mul_support, ``add_realize, ``mul_realize,
      ``support_derivation, ``add_object, ``mul_object, ``expr_support, ``expr_object] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
end R2657
