import PNP.Intuitionistic.Deduction
import PNP.Intuitionistic.RealizabilityInduction

/-! Uniform realizability of the actual NP-PIND normal-form axiom over the
Buss term language. This supplies an arithmetic axiom scheme to the global
deduction theorem. The full positive-Sigma-b-1 to NP-normal-form translation,
including the PV language extension, is not asserted here.
-/
namespace PNP.Intuitionistic

def npMotive (y : Nat) (t u v : ATerm) : Formula := Formula.bEx y t (.eq u v)

def npPindPremise (x y : Nat) (t u v : ATerm) : Formula :=
  let inst (s : ATerm) := npMotive y (t.subst x s) (u.subst x s) (v.subst x s)
  .conj (inst 0) (.all x (.imp (inst (.half (.var x))) (npMotive y t u v)))

def npPind (x y : Nat) (t u v : ATerm) : Formula :=
  .imp (npPindPremise x y t u v) (.all x (npMotive y t u v))

abbrev NPData := Ty.prod .nat (.prod .unit .unit)
abbrev NPPremise := Ty.prod NPData (.arr .nat (.arr NPData NPData))

theorem npMotive_realizes (y : Nat) (t u v : ATerm) (ρ : NEnv) (r : NPData.Val)
    (hy : y ∉ t.vars) :
    Realizes (npMotive y t u v) ρ r ↔
      r.1 ≤ t.eval ρ ∧ u.eval (ρ.set y r.1) = v.eval (ρ.set y r.1) := by
  change (ρ.set y r.1 y ≤ t.eval (ρ.set y r.1) ∧ _) ↔ _
  rw [NEnv.set_same, t.eval_set_fresh ρ y r.1 hy]
  rfl

theorem npMotive_subst_realizes (x y : Nat) (t u v s : ATerm) (ρ : NEnv)
    (r : NPData.Val) (hxy : x ≠ y) (hys : y ∉ s.vars) :
    Realizes (npMotive y (t.subst x s) (u.subst x s) (v.subst x s)) ρ r ↔
      Realizes (npMotive y t u v) (ρ.set x (s.eval ρ)) r := by
  have he : (ρ.set y r.1).set x (s.eval (ρ.set y r.1)) =
      (ρ.set x (s.eval ρ)).set y r.1 := by
    rw [s.eval_set_fresh ρ y r.1 hys, NEnv.set_comm ρ y x _ _ (Ne.symm hxy)]
  simp only [npMotive, Formula.bEx, Realizes, ATerm.eval, NEnv.set_same,
    ATerm.eval_subst, he]

/-- A program for the complete axiom realizer, including the unit-valued
atomic data that the numerical induction lemma erases. -/
def npPindProgram {Δ : List Ty} (bound : Term (.nat :: Δ) .nat) :
    Term Δ (.arr NPPremise (.arr .nat NPData)) :=
  let tb : Term (NPPremise :: Δ) (.arr .nat .nat) :=
    .lam (bound.rename (Ren.lift (Var.there : Ren Δ (NPPremise :: Δ))))
  let b : Term (NPPremise :: Δ) .nat := .fst (.fst (.var .here))
  let step : Term (NPPremise :: Δ) (.arr .nat (.arr .nat .nat)) :=
    .lam (.lam (.fst (.app
      (.app (.snd (.var (.there (.there .here)))) (.var (.there .here)))
      (.pair (.var .here) (.pair .unit .unit)))))
  let witness : Term (NPPremise :: Δ) (.arr .nat .nat) :=
    .app (.app (.app inductionProgram.closed tb) b) step
  .lam (.lam (.pair (.app witness.weaken (.var .here)) (.pair .unit .unit)))

theorem npPindProgram_eval {Δ : List Ty} (bound : Term (.nat :: Δ) .nat) (ρ : Env Δ)
    (r : NPPremise.Val) (n : Nat) :
    (npPindProgram bound).eval ρ r n =
      (boundedWitness r.1.1 (fun x y => (r.2 x (y, ((), ()))).1)
        (fun x => bound.eval (Env.cons x ρ)) n, ((), ())) := by
  simp only [npPindProgram, Term.eval, Term.eval_weaken, Term.eval_closed,
    inductionProgram_eval, Term.eval_rename, Env.cons]
  congr 3
  funext x
  congr 1
  funext a w
  cases w <;> rfl

theorem npPind_realizer (x y : Nat) (t u v : ATerm) (hxy : x ≠ y) (hy : y ∉ t.vars)
    (ρ : NEnv) (r : H NPPremise)
    (hr : Realizes (npPindPremise x y t u v) ρ r.val) :
    ∀ n, Realizes (npMotive y t u v) (ρ.set x n)
      (boundedWitness r.val.1.1 (fun n w => (r.val.2 n (w, ((), ()))).1)
        (fun n => t.eval (ρ.set x n)) n, ((), ())) := by
  have hbase := (npMotive_subst_realizes x y t u v 0 ρ r.val.1 hxy (by simp [ATerm.vars])).mp hr.1
  have hb := (npMotive_realizes y t u v (ρ.set x 0) r.val.1 hy).mp hbase
  have hstep (n w : Nat)
      (hw : w ≤ t.eval (ρ.set x (n / 2)) ∧
        u.eval ((ρ.set x (n / 2)).set y w) = v.eval ((ρ.set x (n / 2)).set y w)) :
      (r.val.2 n (w, ((), ()))).1 ≤ t.eval (ρ.set x n) ∧
        u.eval ((ρ.set x n).set y (r.val.2 n (w, ((), ()))).1) =
          v.eval ((ρ.set x n).set y (r.val.2 n (w, ((), ()))).1) := by
    let rwit : H NPData := (H.num w).pair (H.unit.pair H.unit)
    have hprev := (npMotive_realizes y t u v (ρ.set x (n / 2)) rwit.val hy).mpr hw
    have hs : Realizes
        (npMotive y (t.subst x (.half (.var x))) (u.subst x (.half (.var x)))
          (v.subst x (.half (.var x)))) (ρ.set x n) rwit.val := by
      apply (npMotive_subst_realizes x y t u v (.half (.var x)) _ rwit.val hxy
        (by simp [ATerm.vars, Ne.symm hxy])).mpr
      simpa only [ATerm.eval, NEnv.set_same, NEnv.set_overwrite] using hprev
    exact (npMotive_realizes y t u v (ρ.set x n) _ hy).mp (hr.2 n rwit hs)
  have hh := boundedWitness_correct (fun n => t.eval (ρ.set x n))
    (fun n w => u.eval ((ρ.set x n).set y w) = v.eval ((ρ.set x n).set y w))
    r.val.1.1 (fun n w => (r.val.2 n (w, ((), ()))).1) hb hstep
  intro n
  exact (npMotive_realizes y t u v (ρ.set x n) _ hy).mpr (hh n)

theorem npPind_uniform (x y : Nat) (t u v : ATerm) (hxy : x ≠ y) (hy : y ∉ t.vars) :
    Uniform (npPind x y t u v) := by
  intro Δ σ
  let bound : Term (.nat :: Δ) .nat :=
    t.program (fun i => if i = x then .var .here else (σ i).weaken)
  refine ⟨npPindProgram bound, ?_⟩
  intro ρ hρ r hr n
  have he : (fun n => bound.eval (Env.cons n ρ)) =
      (fun n => t.eval (NEnv.set (fun i => (σ i).eval ρ) x n)) := by
    funext n
    rw [ATerm.eval_program]
    congr 1
    funext i
    by_cases hi : i = x <;> simp [Term.eval, Env.cons, NEnv.set, hi]
  have hh := npPind_realizer x y t u v hxy hy (fun i => (σ i).eval ρ) r hr n
  change Realizes (npMotive y t u v) _ ((npPindProgram bound).eval ρ r.val n)
  rw [npPindProgram_eval, he]
  exact hh

end PNP.Intuitionistic
