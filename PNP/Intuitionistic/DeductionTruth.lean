import PNP.Intuitionistic.Deduction
import PNP.Intuitionistic.ArithmeticSemantics

/-! Ordinary standard-model soundness for the same concrete proof calculus.
This is separate from ordinary modified realizability, whose realizers do not
in general imply standard truth.
-/
namespace PNP.Intuitionistic

theorem Formula.truth_set_fresh (A : Formula) (ρ : NEnv) (v n : Nat)
    (h : v ∉ A.freeVars) : A.truth (ρ.set v n) ↔ A.truth ρ := by
  apply A.truth_congr
  intro i hi
  have hn : i ≠ v := by intro he; subst i; exact h hi
  simp [NEnv.set, hn]

theorem LogicalAxiom.truth {A : Formula} (h : LogicalAxiom A) (ρ : NEnv) : A.truth ρ := by
  cases h with
  | k A B => exact fun ha _ => ha
  | s A B C => exact fun hf hg ha => hf ha (hg ha)
  | pair A B => exact fun ha hb => ⟨ha, hb⟩
  | left A B => exact And.left
  | right A B => exact And.right
  | inl A B => exact Or.inl
  | inr A B => exact Or.inr
  | cases A B C => exact fun hf hg hor => hor.elim hf hg
  | absurd A => exact fun hf => False.elim (Nat.noConfusion hf)
  | allElim A v t fresh =>
      exact fun hf => (A.truth_subst t v ρ fresh).mpr (hf (t.eval ρ))
  | exIntro A v t fresh =>
      exact fun ha => ⟨t.eval ρ, (A.truth_subst t v ρ fresh).mp ha⟩
  | allShift A B v fresh =>
      exact fun hf ha n => hf n ((A.truth_set_fresh ρ v n fresh).mpr ha)
  | exShift A B v fresh =>
      rintro hf ⟨n, ha⟩
      exact (B.truth_set_fresh ρ v n fresh).mp (hf n ha)
  | eqRefl t => rfl
  | eqSubst A v s t hs ht =>
      intro he ha
      apply (A.truth_subst t v ρ ht).mpr
      change s.eval ρ = t.eval ρ at he
      rw [← he]
      exact (A.truth_subst s v ρ hs).mp ha

theorem Deduction.truth_sound {Ax : Formula → Prop}
    (axioms : ∀ A, Ax A → ∀ ρ, A.truth ρ) {Γ : List Formula} {A : Formula}
    (d : Deduction Ax Γ A) (ρ : NEnv) (hs : ∀ B ∈ Γ, B.truth ρ) : A.truth ρ := by
  induction d generalizing ρ with
  | ax h => exact axioms _ h ρ
  | hyp h => exact hs _ h
  | logic h => exact h.truth ρ
  | mp _ _ ih₁ ih₂ => exact ih₁ ρ hs (ih₂ ρ hs)
  | gen v fresh d ih =>
      intro n
      apply ih (ρ.set v n)
      intro B hB
      exact (B.truth_set_fresh ρ v n (fresh B hB)).mpr (hs B hB)

theorem Deduction.consistent_of_truth {Ax : Formula → Prop}
    (axioms : ∀ A, Ax A → ∀ ρ, A.truth ρ) (A : Formula) (ρ : NEnv)
    (hA : A.truth ρ) : ¬ Deduction Ax [A] Formula.bot := by
  intro d
  have h := d.truth_sound axioms ρ (fun B hB => by
    have he : B = A := by simpa using hB
    subst B; exact hA)
  exact Nat.noConfusion h

end PNP.Intuitionistic
