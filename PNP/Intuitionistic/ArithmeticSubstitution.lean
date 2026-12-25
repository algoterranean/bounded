import PNP.Intuitionistic.Realizability

/-! Capture-checked substitution for the named first-order syntax.
The side condition is syntactic. It does not assume semantic soundness of an
inference rule. The interpretation commutes with admissible substitution.
-/
namespace PNP.Intuitionistic

def ATerm.subst (t : ATerm) (v : Nat) (s : ATerm) : ATerm := match t with
  | .var w => if w = v then s else .var w
  | .num n => .num n
  | .add t u => .add (t.subst v s) (u.subst v s)
  | .mul t u => .mul (t.subst v s) (u.subst v s)
  | .half t => .half (t.subst v s)
  | .len t => .len (t.subst v s)
  | .smash t u => .smash (t.subst v s) (u.subst v s)

theorem ATerm.eval_subst (t s : ATerm) (v : Nat) (ρ : NEnv) :
    (t.subst v s).eval ρ = t.eval (ρ.set v (s.eval ρ)) := by
  induction t with
  | var w => by_cases h : w = v <;> simp [subst, eval, NEnv.set, h]
  | num => rfl
  | add | mul | half | len | smash => simp_all [subst, eval]

def Formula.subst (v : Nat) (s : ATerm) : Formula → Formula
  | .eq t u => .eq (t.subst v s) (u.subst v s)
  | .le t u => .le (t.subst v s) (u.subst v s)
  | .conj A B => .conj (A.subst v s) (B.subst v s)
  | .disj A B => .disj (A.subst v s) (B.subst v s)
  | .imp A B => .imp (A.subst v s) (B.subst v s)
  | .all w A => if w = v then .all w A else .all w (A.subst v s)
  | .ex w A => if w = v then .ex w A else .ex w (A.subst v s)

/-- Conservative free-for condition: substitution stops at a binder for v;
otherwise that binder must not capture any variable of the replacement. -/
def Formula.FreeFor (s : ATerm) (v : Nat) : Formula → Prop
  | .eq _ _ | .le _ _ => True
  | .conj A B | .disj A B | .imp A B => A.FreeFor s v ∧ B.FreeFor s v
  | .all w A | .ex w A => w = v ∨ (w ∉ s.vars ∧ A.FreeFor s v)

theorem Formula.rty_subst (A : Formula) (v : Nat) (s : ATerm) :
    (A.subst v s).rty = A.rty := by
  induction A <;> simp_all [subst, rty] <;> split <;> simp_all [rty]

@[simp] theorem NEnv.set_overwrite (ρ : NEnv) (v a b : Nat) :
    (ρ.set v a).set v b = ρ.set v b := by
  funext i
  by_cases h : i = v <;> simp [set, h]

theorem NEnv.set_comm (ρ : NEnv) (v w a b : Nat) (h : v ≠ w) :
    (ρ.set v a).set w b = (ρ.set w b).set v a := by
  funext i
  by_cases hv : i = v <;> by_cases hw : i = w <;> simp_all [set]

theorem ATerm.eval_set_fresh (t : ATerm) (ρ : NEnv) (v n : Nat) (h : v ∉ t.vars) :
    t.eval (ρ.set v n) = t.eval ρ := by
  induction t <;> simp_all [ATerm.vars, ATerm.eval, NEnv.set, eq_comm]

theorem Formula.truth_subst (A : Formula) (s : ATerm) (v : Nat) (ρ : NEnv)
    (h : A.FreeFor s v) :
    (A.subst v s).truth ρ ↔ A.truth (ρ.set v (s.eval ρ)) := by
  induction A generalizing ρ with
  | eq t u | le t u => simp only [subst, truth, ATerm.eval_subst]
  | conj A B iha ihb | disj A B iha ihb | imp A B iha ihb =>
      simp only [subst, truth, iha ρ h.1, ihb ρ h.2]
  | all w A ih | ex w A ih =>
      by_cases hw : w = v
      · subst w
        simp [subst, truth]
      · have hh := h.resolve_left hw
        have he (n : Nat) : (ρ.set w n).set v (s.eval (ρ.set w n)) =
            (ρ.set v (s.eval ρ)).set w n := by
          rw [s.eval_set_fresh ρ w n hh.1, NEnv.set_comm ρ w v n _ hw]
        simp only [subst, if_neg hw, truth, ih _ hh.2, he]

theorem Realizes.env_congr (A : Formula) {ρ σ : NEnv}
    (h : ∀ v, v ∈ A.freeVars → ρ v = σ v) (r : A.rty.Val) :
    Realizes A ρ r ↔ Realizes A σ r := by
  have termCongr (t : ATerm) {ρ σ : NEnv}
      (h : ∀ v, v ∈ t.vars → ρ v = σ v) : t.eval ρ = t.eval σ := by
    induction t <;> simp_all [ATerm.vars, ATerm.eval]
  induction A generalizing ρ σ with
  | eq s t | le s t =>
      have hs := termCongr s (fun v hv => h v (by simp [Formula.freeVars, hv]))
      have ht := termCongr t (fun v hv => h v (by simp [Formula.freeVars, hv]))
      simp only [Realizes, hs, ht]
  | conj A B iha ihb | disj A B iha ihb | imp A B iha ihb =>
      have ha := iha (ρ := ρ) (σ := σ) (fun v hv => h v (by simp [Formula.freeVars, hv]))
      have hb := ihb (ρ := ρ) (σ := σ) (fun v hv => h v (by simp [Formula.freeVars, hv]))
      simp only [Realizes, ha, hb]
  | all v A ih | ex v A ih =>
      have he (n : Nat) (r : A.rty.Val) :
          Realizes A (ρ.set v n) r ↔ Realizes A (σ.set v n) r := by
        apply ih
        intro j hj
        by_cases hv : j = v
        · simp [NEnv.set, hv]
        · simp only [NEnv.set, if_neg hv]
          exact h j (by simp [Formula.freeVars, hj, hv])
      simp only [Realizes, he]

namespace SubstitutionMeaning

abbrev Meaning := (a : Ty) × (a.Val → Prop)

def ofFormula (A : Formula) (ρ : NEnv) : Meaning := ⟨A.rty, Realizes A ρ⟩

def conj (P Q : Meaning) : Meaning :=
  ⟨.prod P.1 Q.1, fun r => P.2 r.1 ∧ Q.2 r.2⟩

def disj (P Q : Meaning) : Meaning :=
  ⟨.prod .nat (.prod P.1 Q.1), fun r =>
    (r.1 = 0 ∧ P.2 r.2.1) ∨ (r.1 ≠ 0 ∧ Q.2 r.2.2)⟩

def imp (P Q : Meaning) : Meaning :=
  ⟨.arr P.1 Q.1, fun r => ∀ s : H P.1, P.2 s.val → Q.2 (r s.val)⟩

def all (a : Ty) (P : Nat → a.Val → Prop) : Meaning :=
  ⟨.arr .nat a, fun r => ∀ n, P n (r n)⟩

def ex (a : Ty) (P : Nat → a.Val → Prop) : Meaning :=
  ⟨.prod .nat a, fun r => P r.1 r.2⟩

theorem all_congr {a b : Ty} {P : Nat → a.Val → Prop} {Q : Nat → b.Val → Prop}
    (h : ∀ n, (⟨a, P n⟩ : Meaning) = ⟨b, Q n⟩) : all a P = all b Q := by
  have hab := congrArg Sigma.fst (h 0)
  dsimp at hab
  subst b
  have hpq : P = Q := by
    funext n
    exact eq_of_heq (Sigma.mk.inj (h n)).2
  rw [hpq]

theorem ex_congr {a b : Ty} {P : Nat → a.Val → Prop} {Q : Nat → b.Val → Prop}
    (h : ∀ n, (⟨a, P n⟩ : Meaning) = ⟨b, Q n⟩) : ex a P = ex b Q := by
  have hab := congrArg Sigma.fst (h 0)
  dsimp at hab
  subst b
  have hpq : P = Q := by
    funext n
    exact eq_of_heq (Sigma.mk.inj (h n)).2
  rw [hpq]

theorem subst (A : Formula) (s : ATerm) (v : Nat) (ρ : NEnv)
    (h : A.FreeFor s v) :
    ofFormula (A.subst v s) ρ = ofFormula A (ρ.set v (s.eval ρ)) := by
  induction A generalizing ρ with
  | eq t u | le t u =>
      simp only [Formula.subst, ofFormula, Formula.rty, Realizes, ATerm.eval_subst]
  | conj A B iha ihb =>
      have he := congr (congrArg conj (iha ρ h.1)) (ihb ρ h.2)
      exact he
  | disj A B iha ihb =>
      have he := congr (congrArg disj (iha ρ h.1)) (ihb ρ h.2)
      exact he
  | imp A B iha ihb =>
      have he := congr (congrArg imp (iha ρ h.1)) (ihb ρ h.2)
      exact he
  | all w A ih =>
      by_cases hw : w = v
      · subst w
        simp only [Formula.subst, ite_true]
        apply all_congr
        intro n
        simp only [NEnv.set_overwrite]
      · have hh := h.resolve_left hw
        simp only [Formula.subst, if_neg hw]
        apply all_congr
        intro n
        have hi := ih (ρ.set w n) hh.2
        rw [s.eval_set_fresh ρ w n hh.1, NEnv.set_comm ρ w v n _ hw] at hi
        exact hi
  | ex w A ih =>
      by_cases hw : w = v
      · subst w
        simp only [Formula.subst, ite_true]
        apply ex_congr (P := fun n => Realizes A (ρ.set v n))
          (Q := fun n => Realizes A ((ρ.set v (s.eval ρ)).set v n))
        intro n
        simp only [NEnv.set_overwrite]
      · have hh := h.resolve_left hw
        simp only [Formula.subst, if_neg hw]
        apply ex_congr (P := fun n => Realizes (A.subst v s) (ρ.set w n))
          (Q := fun n => Realizes A ((ρ.set v (s.eval ρ)).set w n))
        intro n
        have hi := ih (ρ.set w n) hh.2
        rw [s.eval_set_fresh ρ w n hh.1, NEnv.set_comm ρ w v n _ hw] at hi
        exact hi

end SubstitutionMeaning

def H.cast {a b : Ty} (h : a = b) (r : H a) : H b := h ▸ r

theorem Realizes.subst (A : Formula) (s : ATerm) (v : Nat) (ρ : NEnv)
    (h : A.FreeFor s v) (r : H A.rty) :
    Realizes (A.subst v s) ρ (r.cast (A.rty_subst v s).symm).val ↔
      Realizes A (ρ.set v (s.eval ρ)) r.val := by
  have he := SubstitutionMeaning.subst A s v ρ h
  have transport {a b : Ty} (P : a.Val → Prop) (Q : b.Val → Prop)
      (he : (⟨a, P⟩ : SubstitutionMeaning.Meaning) = ⟨b, Q⟩)
      (ht : b = a) (r : H b) : P (r.cast ht).val ↔ Q r.val := by
    subst a
    have hpq := eq_of_heq (Sigma.mk.inj he).2
    subst Q
    rfl
  exact transport _ _ he _ r

end PNP.Intuitionistic
