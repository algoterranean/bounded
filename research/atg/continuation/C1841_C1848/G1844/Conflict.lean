import Std
namespace G1844

inductive Atom (I : Type) where
  | pos : I → Atom I
  | neg : I → Atom I
  | edge : I → I → Atom I

def witnessed {I : Type} (U V : I → Prop) : Atom I → Prop
  | .pos i => U i
  | .neg i => V i
  | .edge i j => V i ∨ U j

def actual {I : Type} (t : I → Prop) : Atom I → Prop
  | .pos i => t i
  | .neg i => ¬t i
  | .edge i j => ¬t i ∨ t j

def upper {I : Type} (α : I → Option Bool) : Atom I → Prop
  | .pos i => α i ≠ some false
  | .neg i => α i ≠ some true
  | .edge i j => α i ≠ some true ∨ α j ≠ some false

def ExtendsSide {I : Type} (α : I → Option Bool) (t : I → Prop) : Prop :=
  ∀ i, (α i = some true → t i) ∧ (α i = some false → ¬t i)

theorem witness_side {I : Type} (U V : I → Prop)
    (disj : ∀ i, U i → V i → False) (a : Atom I) :
    witnessed U V a → actual U a := by
  cases a with
  | pos i => exact fun h => h
  | neg i => exact fun hv hu => disj i hu hv
  | edge i j =>
    intro h
    cases h with
    | inl hv => exact Or.inl (fun hu => disj i hu hv)
    | inr hu => exact Or.inr hu

theorem upper_dominates {I : Type} (α : I → Option Bool) (t : I → Prop)
    (ex : ExtendsSide α t) (a : Atom I) : actual t a → upper α a := by
  cases a with
  | pos i => exact fun h hf => (ex i).2 hf h
  | neg i => exact fun h ht => h ((ex i).1 ht)
  | edge i j =>
    intro h
    cases h with
    | inl hv => exact Or.inl (fun ht => hv ((ex i).1 ht))
    | inr hu => exact Or.inr (fun hf => (ex j).2 hf hu)

theorem conflict_sound {I L : Type} (atoms : L → Atom I)
    (α : I → Option Bool) (t : I → Prop) (C : (L → Prop) → Prop)
    (mono : ∀ x y, (∀ l, x l → y l) → C x → C y)
    (falseUpper : ¬ C (fun l => upper α (atoms l)))
    (trueActual : C (fun l => actual t (atoms l))) : ¬ ExtendsSide α t := by
  intro ex
  apply falseUpper
  exact mono _ _ (fun l => upper_dominates α t ex (atoms l)) trueActual

theorem witnessed_conflict {I L : Type} (atoms : L → Atom I)
    (α : I → Option Bool) (U V : I → Prop) (C : (L → Prop) → Prop)
    (mono : ∀ x y, (∀ l, x l → y l) → C x → C y)
    (disj : ∀ i, U i → V i → False)
    (ext : ExtendsSide α U)
    (falseUpper : ¬ C (fun l => upper α (atoms l)))
    (w : L → Prop) (selected : ∀ l, w l → witnessed U V (atoms l))
    (success : C w) : False := by
  have h : C (fun l => actual U (atoms l)) :=
    mono _ _ (fun l hw => witness_side U V disj (atoms l) (selected l hw)) success
  exact conflict_sound atoms α U C mono falseUpper h ext

theorem jump_disjunction (a b c d : Prop)
    (start : a) (finish : ¬d)
    (branch : (¬a ∨ b) ∨ (¬a ∨ c))
    (bd : ¬b ∨ d) (cd : ¬c ∨ d) : False := by
  have nb : ¬b := fun hb => bd.elim (fun h => h hb) finish
  have nc : ¬c := fun hc => cd.elim (fun h => h hc) finish
  exact branch.elim (fun h => h.elim (fun h' => h' start) nb)
    (fun h => h.elim (fun h' => h' start) nc)

#print axioms witness_side
#print axioms upper_dominates
#print axioms conflict_sound
#print axioms witnessed_conflict
#print axioms jump_disjunction
end G1844
