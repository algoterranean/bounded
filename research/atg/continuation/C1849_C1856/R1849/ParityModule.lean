import Std
namespace R1849

def parity {ι : Type} (xs : List ι) (a : ι → Bool) : Bool :=
  match xs with
  | [] => false
  | i :: is => a i ^^ parity is a

theorem ownerJoin {ι : Type} (xs ys : List ι) (a : ι → Bool) :
    parity (xs ++ ys) a = (parity xs a ^^ parity ys a) := by
  induction xs with
  | nil => simp [parity]
  | cons i is ih =>
    simp only [List.cons_append, parity, ih]
    cases a i <;> cases parity is a <;> cases parity ys a <;> decide

theorem parityXor {ι : Type} (xs : List ι) (a b : ι → Bool) :
    parity xs (fun i => a i ^^ b i) = (parity xs a ^^ parity xs b) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [parity, ih]
    cases a i <;> cases b i <;> cases parity is a <;> cases parity is b <;> decide

theorem strictExpansion {α : Type} (span : α → Prop) (probe : α → Bool)
    (label : α) (ann : ∀ x, span x → probe x = false)
    (hit : probe label = true) : ¬ span label := by
  intro h
  have f := ann label h
  rw [hit] at f
  exact Bool.noConfusion f

theorem trueLabelSurvives {α β : Type} (valid : α → Prop)
    (label : β → α) (nonzero : β → Prop) (filter : α → Prop)
    (t : α) (actual : valid t)
    (coverage : valid t → ∃ w, nonzero w ∧ label w = t)
    (preserve : ∀ x, valid x → filter x) :
    ∃ w, nonzero w ∧ label w = t ∧ filter (label w) := by
  obtain ⟨w, hw, ht⟩ := coverage actual
  exact ⟨w,hw,ht,ht ▸ preserve t actual⟩

theorem learnedValid {α β : Type} (label : β → α)
    (nonzero : β → Prop) (filter : α → Prop) (eq : α → Prop)
    (t : α) (cover : ∃ w, nonzero w ∧ label w = t ∧ filter (label w))
    (proved : ∀ w, nonzero w → filter (label w) → eq (label w)) : eq t := by
  obtain ⟨w,hw,ht,hf⟩ := cover
  exact ht ▸ proved w hw hf

theorem actualNonlinearCycle (x y z r : Bool)
    (eqXY : x = y) (eqZ : z = (x && y)) (eqR : r = (z ^^ x)) :
    r = false := by
  subst y
  subst z
  subst r
  cases x <;> decide

#print axioms ownerJoin
#print axioms parityXor
#print axioms strictExpansion
#print axioms trueLabelSurvives
#print axioms learnedValid
#print axioms actualNonlinearCycle
end R1849
