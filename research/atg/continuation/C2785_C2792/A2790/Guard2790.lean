import Std
namespace A2790

def guard {Input Out : Type} [DecidableEq Input] (special : Input) (no : Out)
    (base : Input → Out) (x : Input) : Out :=
  if x=special then no else base x

theorem exact_special {Input Out : Type} [DecidableEq Input] (s : Input)
    (no : Out) (base : Input → Out) : guard s no base s = no := by simp [guard]

theorem outside_exact {Input Out : Type} [DecidableEq Input] {s x : Input}
    (h : x≠s) (no : Out) (base : Input → Out) :
    guard s no base x = base x := by simp [guard,h]

/-- An omitted positive instance cannot be hit by a represented valid request. -/
theorem preserve_positive {Input Witness Out : Type} [DecidableEq Input]
    (R : Input → Witness → Prop) (s : Input) (omitted : ∀ w, ¬R s w)
    (no : Out) (base : Input→Out) (good : Input→Out→Prop)
    (goodBase : ∀ x w, R x w → good x (base x)) :
    ∀ x w, R x w → good x (guard s no base x) := by
  intro x w h
  have ne : x≠s := fun e => omitted w (e ▸ h)
  rw [outside_exact ne]
  exact goodBase x w h

/-- Standard input set is disjoint from an ambient-positive omitted instance,
if actual standard positives have represented witnesses. -/
theorem standard_disjoint {Input Witness : Type} (std : Input→Prop)
    (ambient : Input→Prop) (R : Input→Witness→Prop) (s : Input)
    (h : ambient s) (omitted : ∀ w, ¬R s w)
    (completeStd : ∀ x, std x → ambient x → ∃ w,R x w) :
    ¬std s := by
  intro hs
  obtain ⟨w,hw⟩ := completeStd s hs h
  exact omitted w hw

theorem preserve_standard {Input Witness Out : Type} [DecidableEq Input]
    (std : Input→Prop) (ambient : Input→Prop) (R : Input→Witness→Prop) (s : Input)
    (h : ambient s) (omitted : ∀ w, ¬R s w)
    (completeStd : ∀ x, std x → ambient x → ∃ w,R x w)
    (no : Out) (base : Input→Out) :
    ∀ x, std x → guard s no base x=base x := by
  intro x hx
  apply outside_exact
  intro e
  exact standard_disjoint std ambient R s h omitted completeStd (e ▸ hx)

#print axioms exact_special
#print axioms outside_exact
#print axioms preserve_positive
#print axioms standard_disjoint
#print axioms preserve_standard
end A2790
