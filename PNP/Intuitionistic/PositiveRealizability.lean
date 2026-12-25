import PNP.Intuitionistic.PositiveFormula

/-! Uniform canonical realizers obtained by concrete bounded exhaustive
search. These programs have polynomial output length, but their running time
is not claimed to be polynomial. No truth predicate is a program primitive.
-/
namespace PNP.Intuitionistic

def PositiveFormula.test {Δ : List Ty} (σ : Nat → Term Δ .nat) :
    PositiveFormula → Term Δ .nat
  | .eq s t => .app (.app (.prim .equal) (s.program σ)) (t.program σ)
  | .le s t => .app (.app (.prim .le) (s.program σ)) (t.program σ)
  | .conj A B => .cond (A.test σ) (B.test σ) (.num 1)
  | .disj A B => .cond (A.test σ) (.num 0) (B.test σ)
  | .ex v t _ A =>
      let search := .app (.app (.prim .search) (.lam (A.test (bindNumeric σ v))))
        (t.program σ)
      .app (.app (.prim .le) search) (t.program σ)
  | .all v t _ A =>
      let bound := .app (.prim .len) (t.program σ)
      let search := .app (.app (.prim .search)
        (.lam (.cond (A.test (bindNumeric σ v)) (.num 1) (.num 0)))) bound
      .app (.app (.prim .le) (.app (.app (.prim .add) bound) (.num 1))) search

theorem PositiveFormula.test_correct (A : PositiveFormula)
    {Δ : List Ty} (σ : Nat → Term Δ .nat) (ρ : Env Δ) :
    (A.test σ).eval ρ = 0 ↔ A.truth (fun i => (σ i).eval ρ) := by
  induction A generalizing Δ with
  | eq s t | le s t => simp [test, Term.eval, Prim.eval, ATerm.eval_program, truth]
  | conj A B iha ihb | disj A B iha ihb =>
      have ha := iha σ ρ
      have hb := ihb σ ρ
      by_cases ht : A.truth (fun i => (σ i).eval ρ)
      · have hz := ha.mpr ht
        simp [test, Term.eval, hz, truth, ht, hb]
      · have hz : (A.test σ).eval ρ ≠ 0 := fun hz => ht (ha.mp hz)
        simp [test, Term.eval, hz, truth, ht, hb]
  | ex v t fresh A ih =>
      simp only [test, Term.eval, Prim.eval, ATerm.eval_program,
        ite_eq_left_iff, Nat.one_ne_zero, imp_false, Decidable.not_not]
      rw [boundedSearch_found]
      have he (n : Nat) := ih (bindNumeric σ v) (Env.cons n ρ)
      simp only [bindNumeric_eval] at he
      simp only [he, truth]
  | all v t fresh A ih =>
      simp only [test, Term.eval, Prim.eval, ATerm.eval_program,
        ite_eq_left_iff, Nat.one_ne_zero, imp_false, Decidable.not_not]
      rw [boundedSearch_all]
      have he (n : Nat) := ih (bindNumeric σ v) (Env.cons n ρ)
      simp only [bindNumeric_eval] at he
      simp only [he, truth]

def PositiveFormula.realizer {Δ : List Ty} (σ : Nat → Term Δ .nat) :
    (A : PositiveFormula) → Term Δ A.formula.rty
  | .eq _ _ | .le _ _ => .unit
  | .conj A B => .pair (A.realizer σ) (B.realizer σ)
  | .disj A B => .pair (A.test σ) (.pair (A.realizer σ) (B.realizer σ))
  | .ex v t _ A =>
      let witness := .app (.app (.prim .search) (.lam (A.test (bindNumeric σ v))))
        (t.program σ)
      .pair witness (.pair .unit (.app (.lam (A.realizer (bindNumeric σ v))) witness))
  | .all v t _ A =>
      let guard : Term (.nat :: Δ) .nat := .app (.app (.prim .le)
        (.app (.app (.prim .add) (.app (.prim .len) (t.program σ).weaken)) (.num 1)))
          (.var .here)
      .lam (.pair guard (.pair .unit (A.realizer (bindNumeric σ v))))

theorem PositiveFormula.realizer_correct (A : PositiveFormula)
    {Δ : List Ty} (σ : Nat → Term Δ .nat) (ρ : Env Δ)
    (ht : A.truth (fun i => (σ i).eval ρ)) :
    Realizes A.formula (fun i => (σ i).eval ρ) ((A.realizer σ).eval ρ) := by
  induction A generalizing Δ with
  | eq | le => exact ht
  | conj A B iha ihb => exact ⟨iha σ ρ ht.1, ihb σ ρ ht.2⟩
  | disj A B iha ihb =>
      by_cases ha : A.truth (fun i => (σ i).eval ρ)
      · exact Or.inl ⟨(A.test_correct σ ρ).mpr ha, iha σ ρ ha⟩
      · exact Or.inr ⟨fun hz => ha ((A.test_correct σ ρ).mp hz),
          ihb σ ρ (ht.resolve_left ha)⟩
  | ex v t fresh A ih =>
      let env : NEnv := fun i => (σ i).eval ρ
      let pred := fun n => (A.test (bindNumeric σ v)).eval (Env.cons n ρ)
      let w := boundedSearch pred (t.eval env)
      have he (n : Nat) : pred n = 0 ↔ A.truth (env.set v n) := by
        simpa only [bindNumeric_eval] using A.test_correct (bindNumeric σ v) (Env.cons n ρ)
      have hw : w ≤ t.eval env := (boundedSearch_found pred (t.eval env)).mpr (by
        obtain ⟨n, hn, ha⟩ := ht
        exact ⟨n, hn, (he n).mpr ha⟩)
      have ha := (he w).mp (boundedSearch_zero pred (t.eval env) hw)
      have hi := ih (bindNumeric σ v) (Env.cons w ρ) (by simpa only [bindNumeric_eval] using ha)
      change Realizes (Formula.bEx v t A.formula) env _
      simp only [realizer, Term.eval, Prim.eval, ATerm.eval_program]
      change env.set v w v ≤ t.eval (env.set v w) ∧ _
      exact ⟨by simpa only [NEnv.set_same, t.eval_set_fresh _ _ _ fresh] using hw,
        by simpa only [bindNumeric_eval] using hi⟩
  | all v t fresh A ih =>
      let env : NEnv := fun i => (σ i).eval ρ
      intro n
      have he : t.eval (env.set v n) = t.eval env := t.eval_set_fresh _ _ _ fresh
      by_cases hout : bitLength (t.eval env) + 1 ≤ n
      · apply Or.inl
        constructor
        · simp [realizer, Term.eval, Prim.eval, ATerm.eval_program, env, hout, Env.cons]
        · change bitLength (t.eval (env.set v n)) + 1 ≤ env.set v n v
          simpa only [he, NEnv.set_same] using hout
      · apply Or.inr
        constructor
        · simp [realizer, Term.eval, Prim.eval, ATerm.eval_program, env, hout, Env.cons]
        · have hi := ih (bindNumeric σ v) (Env.cons n ρ) (by
            rw [bindNumeric_eval]
            exact ht n (by change n ≤ bitLength (t.eval env); omega))
          simpa only [realizer, Term.eval, bindNumeric_eval] using hi

end PNP.Intuitionistic
