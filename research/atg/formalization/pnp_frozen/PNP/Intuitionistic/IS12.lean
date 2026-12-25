import PNP.Intuitionistic.BasicArithmetic
import PNP.Intuitionistic.PositiveRealizability
import PNP.Intuitionistic.DeductionTruth

/-! The concrete Cook--Urquhart IS^1_2 axiom set: twenty-one BASIC schemas,
PIND for every positive Sigma-b-1 motive, and numeral abbreviation equations.
Both ordinary truth and uniform
modified realizability are proved for this axiom set. The realizability
domain contains bounded exhaustive search; only polynomial output length,
not polynomial running time, is needed for the consistency application.
-/
namespace PNP.Intuitionistic

theorem Formula.freeFor_self (A : Formula) (s : ATerm) (v : Nat)
    (hs : ∀ w ∈ s.vars, w = v) : A.FreeFor s v := by
  induction A with
  | eq | le => trivial
  | conj A B iha ihb | disj A B iha ihb | imp A B iha ihb => exact ⟨iha, ihb⟩
  | all w A ih | ex w A ih =>
      by_cases hw : w = v
      · exact Or.inl hw
      · exact Or.inr ⟨fun hm => hw (hs w hm), ih⟩

theorem Formula.freeFor_zero (A : Formula) (v : Nat) : A.FreeFor 0 v :=
  A.freeFor_self 0 v (by simp [ATerm.vars])

theorem Formula.freeFor_half (A : Formula) (v : Nat) : A.FreeFor (.half (.var v)) v :=
  A.freeFor_self (.half (.var v)) v (by simp [ATerm.vars])

def pindPremise (x : Nat) (A : Formula) : Formula :=
  .conj (A.subst x 0) (.all x (.imp (A.subst x (.half (.var x))) A))

def pind (x : Nat) (A : Formula) : Formula :=
  .imp (pindPremise x A) (.all x A)

/-- Truth of notation induction uses ordinary well-founded induction in the
metatheory; it is not a premise about the object theory's consistency. -/
theorem pind_truth (x : Nat) (A : Formula) (ρ : NEnv) : (pind x A).truth ρ := by
  intro h n
  have hb := (A.truth_subst 0 x ρ (A.freeFor_zero x)).mp h.1
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hn : n = 0
      · subst n; exact hb
      · apply h.2 n
        apply (A.truth_subst (.half (.var x)) x (ρ.set x n) (A.freeFor_half x)).mpr
        simp only [ATerm.eval, NEnv.set_same, NEnv.set_overwrite]
        exact ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))

noncomputable def PositiveFormula.canonical (A : PositiveFormula) (ρ : NEnv) :
    H A.formula.rty := H.ofTerm (A.realizer (fun i => .num (ρ i)))

theorem PositiveFormula.canonical_correct (A : PositiveFormula) (ρ : NEnv)
    (ht : A.truth ρ) : Realizes A.formula ρ (A.canonical ρ).val :=
  A.realizer_correct (fun i => .num (ρ i)) Env.nil ht

theorem PositiveFormula.pindPremise_truth (A : PositiveFormula) (x : Nat) (ρ : NEnv)
    (r : H (pindPremise x A.formula).rty)
    (hr : Realizes (pindPremise x A.formula) ρ r.val) :
    ∀ n, A.truth (ρ.set x n) := by
  let base : H A.formula.rty := r.fst.cast (A.formula.rty_subst x 0)
  have hbase : Realizes A.formula (ρ.set x 0) base.val := by
    apply (Realizes.subst A.formula 0 x ρ (A.formula.freeFor_zero x) base).mp
    simpa only [base, H.cast_symm] using hr.1
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hn : n = 0
      · subst n; exact A.realizes_truth _ _ hbase
      · have hp := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
        let previous := A.canonical (ρ.set x (n / 2))
        let input := previous.cast (A.formula.rty_subst x (.half (.var x))).symm
        have hi : Realizes (A.formula.subst x (.half (.var x))) (ρ.set x n) input.val := by
          apply (Realizes.subst A.formula (.half (.var x)) x (ρ.set x n)
            (A.formula.freeFor_half x) previous).mpr
          simpa only [ATerm.eval, NEnv.set_same, NEnv.set_overwrite] using
            A.canonical_correct _ hp
        exact A.realizes_truth _ _ (hr.2 n input hi)

/-- Full positive-Sigma-b-1 PIND, uniformly in every free numeric parameter.
The program searches for the bounded data; induction proves its correctness. -/
theorem PositiveFormula.pind_uniform (A : PositiveFormula) (x : Nat) :
    Uniform (pind x A.formula) := by
  intro Δ σ
  let body : Term (.nat :: (pindPremise x A.formula).rty :: Δ) A.formula.rty :=
    A.realizer (bindNumeric (fun i => (σ i).weaken) x)
  refine ⟨.lam (.lam body), ?_⟩
  intro ρ _ r hr n
  have ht := A.pindPremise_truth x (fun i => (σ i).eval ρ) r hr n
  have he : (fun i => (bindNumeric (fun i => (σ i).weaken) x i).eval
      (Env.cons n (Env.cons r.val ρ))) =
      NEnv.set (fun i => (σ i).eval ρ) x n := by
    rw [bindNumeric_eval]
    simp only [Term.eval_weaken]
  have hc := A.realizer_correct (bindNumeric (fun i => (σ i).weaken) x)
    (Env.cons n (Env.cons r.val ρ)) (by rw [he]; exact ht)
  simpa only [he] using hc

inductive IS12Axiom : Formula → Prop where
  | basic {A : Formula} : BasicArithmetic.Basic A → IS12Axiom A
  | induction (x : Nat) (A : PositiveFormula) : IS12Axiom (pind x A.formula)
  /-- `ATerm.num` stores a numeral in one constructor. These equations connect
  it to the usual successor abbreviation, rather than leaving free constants. -/
  | numeral (n : Nat) : IS12Axiom (.eq (.num (n + 1)) (.num n + 1))

theorem IS12Axiom.uniform {A : Formula} (h : IS12Axiom A) : Uniform A := by
  cases h with
  | basic h => exact h.uniform
  | induction x A => exact A.pind_uniform x
  | numeral n => exact Formula.qf_uniform _ rfl (fun _ => rfl)

theorem IS12Axiom.truth {A : Formula} (h : IS12Axiom A) (ρ : NEnv) : A.truth ρ := by
  cases h with
  | basic h => exact h.truth ρ
  | induction x A => exact pind_truth x A.formula ρ
  | numeral n => rfl

abbrev IS12 := Deduction IS12Axiom

theorem is12_sound (ρ : NEnv) : DerivationSound IS12 ρ :=
  Deduction.sound (fun _ h => h.uniform) ρ

theorem is12_truth_sound {Γ : List Formula} {A : Formula} (d : IS12 Γ A)
    (ρ : NEnv) (hs : ∀ B ∈ Γ, B.truth ρ) : A.truth ρ :=
  d.truth_sound (fun _ h => h.truth) ρ hs

end PNP.Intuitionistic
