import Std
namespace ATG.Canon3266

/-- Projection into unique represented Val gives a unique canonical lift. -/
theorem unique_canonical {X V C : Type} (valid : X→V→Prop)
    (cp : X→C→Prop) (project : X→C→V) (lift : X→V→C)
    (x : X) (u v : C) (hu : cp x u) (hv : cp x v)
    (hp : ∀ z, cp x z→valid x (project x z))
    (unique : ∀ a b, valid x a→valid x b→a=b) :
    lift x (project x u)=lift x (project x v) := by
  rw [unique _ _ (hp _ hu) (hp _ hv)]

theorem pure_scalar_probe (b : Bool) (n : Nat) :
    (b::List.replicate n true).all id=b := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases b <;> simp [List.replicate_succ]
      <;> simp_all

/-- Repeated scalar factors give no additional independent queried bits. -/
theorem conjunction_reads {α : Type} (labels : List α) (f g : α→Bool)
    (same : ∀x∈labels, f x=g x) : labels.all f=labels.all g := by
  induction labels with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons]
    rw [same a (by simp),ih (by intro x hx;exact same x (by simp [hx]))]

/-- Prefix falsifier product must notice any single changed coordinate. -/
theorem all_zero_flip (n i : Nat) (hi : i<n) :
    ¬(List.range n).all (fun j => decide (j≠i))=true := by
  intro h
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp at hh

#print axioms unique_canonical
#print axioms pure_scalar_probe
#print axioms conjunction_reads
#print axioms all_zero_flip
end ATG.Canon3266
