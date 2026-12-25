import PNP.Intuitionistic.Deduction

/-! Explicit syntax for the positive Sigma-b-1 induction motives of
Cook--Urquhart Section 1. Their bounded universal is the positive expansion
`forall v, |t|+1 <= v or A`, not the implication expansion `Formula.bAll`.
Bounds cannot contain their own quantified variable.
-/
namespace PNP.Intuitionistic

inductive PositiveFormula where
  | eq (s t : ATerm)
  | le (s t : ATerm)
  | conj (A B : PositiveFormula)
  | disj (A B : PositiveFormula)
  | ex (v : Nat) (t : ATerm) (fresh : v ∉ t.vars) (A : PositiveFormula)
  | all (v : Nat) (t : ATerm) (fresh : v ∉ t.vars) (A : PositiveFormula)

def PositiveFormula.formula : PositiveFormula → Formula
  | .eq s t => .eq s t
  | .le s t => .le s t
  | .conj A B => .conj A.formula B.formula
  | .disj A B => .disj A.formula B.formula
  | .ex v t _ A => Formula.bEx v t A.formula
  | .all v t _ A => .all v (.disj (.le (.len t + 1) (.var v)) A.formula)

def PositiveFormula.truth (ρ : NEnv) : PositiveFormula → Prop
  | .eq s t => s.eval ρ = t.eval ρ
  | .le s t => s.eval ρ ≤ t.eval ρ
  | .conj A B => A.truth ρ ∧ B.truth ρ
  | .disj A B => A.truth ρ ∨ B.truth ρ
  | .ex v t _ A => ∃ n, n ≤ t.eval ρ ∧ A.truth (ρ.set v n)
  | .all v t _ A => ∀ n, n ≤ bitLength (t.eval ρ) → A.truth (ρ.set v n)

theorem PositiveFormula.formula_truth (A : PositiveFormula) (ρ : NEnv) :
    A.formula.truth ρ ↔ A.truth ρ := by
  induction A generalizing ρ with
  | eq | le => rfl
  | conj A B iha ihb | disj A B iha ihb =>
      simp only [formula, Formula.truth, truth, iha, ihb]
  | ex v t fresh A ih =>
      simp only [formula, Formula.bEx, Formula.truth, truth, ATerm.eval,
        NEnv.set_same, t.eval_set_fresh _ _ _ fresh, ih]
  | all v t fresh A ih =>
      simp only [formula, Formula.truth, truth, ATerm.eval, NEnv.set_same,
        t.eval_set_fresh _ _ _ fresh, ih]
      constructor
      · intro h n hn
        exact (h n).resolve_left (by omega)
      · intro h n
        by_cases hn : n ≤ bitLength (t.eval ρ)
        · exact Or.inr (h n hn)
        · exact Or.inl (by omega)

/-- Positive realizers imply truth, even for values not known to be in H. -/
theorem PositiveFormula.realizes_truth (A : PositiveFormula) (ρ : NEnv)
    (r : A.formula.rty.Val) (hr : Realizes A.formula ρ r) : A.truth ρ := by
  induction A generalizing ρ with
  | eq | le => exact hr
  | conj A B iha ihb => exact ⟨iha _ _ hr.1, ihb _ _ hr.2⟩
  | disj A B iha ihb =>
      rcases hr with ⟨_, ha⟩ | ⟨_, hb⟩
      · exact Or.inl (iha _ _ ha)
      · exact Or.inr (ihb _ _ hb)
  | ex v t fresh A ih =>
      refine ⟨r.1, ?_, ih _ _ hr.2⟩
      simpa only [Realizes, ATerm.eval, NEnv.set_same,
        t.eval_set_fresh _ _ _ fresh] using hr.1
  | all v t fresh A ih =>
      intro n hn
      rcases hr n with ⟨_, hout⟩ | ⟨_, hin⟩
      · change bitLength (t.eval (ρ.set v n)) + 1 ≤ ρ.set v n v at hout
        rw [t.eval_set_fresh _ _ _ fresh, NEnv.set_same] at hout
        omega
      · exact ih _ _ hin

/-- Bind a named numeric parameter in a typed program environment. -/
def bindNumeric {Δ : List Ty} (σ : Nat → Term Δ .nat) (v : Nat) :
    Nat → Term (.nat :: Δ) .nat :=
  fun i => if i = v then .var .here else (σ i).weaken

@[simp] theorem bindNumeric_eval {Δ : List Ty} (σ : Nat → Term Δ .nat)
    (v n : Nat) (ρ : Env Δ) :
    (fun i => (bindNumeric σ v i).eval (Env.cons n ρ)) =
      NEnv.set (fun i => (σ i).eval ρ) v n := by
  funext i
  by_cases h : i = v <;> simp [bindNumeric, NEnv.set, h, Term.eval, Env.cons]

end PNP.Intuitionistic
