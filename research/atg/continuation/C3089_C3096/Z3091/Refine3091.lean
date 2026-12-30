import Std
namespace ATG.C3091

def Represents {α : Type} (cell : α → Prop) (f g : α → Bool) : Prop :=
  ∀ x, cell x → f x = g x

-- Abstract affine representatives; closure properties hold for genuine
-- F2 affine expressions. AND needs only one extra binary restriction.
theorem affine_and_refine {α : Type} (cell : α → Prop)
    (aff : (α → Bool) → Prop) (f g a b : α → Bool)
    (hfa : Represents cell f a) (hgb : Represents cell g b)
    (hb : aff b) (hz : aff (fun _ => false)) (v : Bool) :
    let sub := fun x => cell x ∧ a x = v
    ∃ c, aff c ∧ Represents sub (fun x => f x && g x) c := by
  intro sub
  cases v with
  | false =>
    refine ⟨fun _ => false,hz,?_⟩
    intro x hx
    simp only [sub] at hx
    change (f x && g x) = false
    rw [hfa x hx.1,hx.2]
    rfl
  | true =>
    refine ⟨b,hb,?_⟩
    intro x hx
    simp only [sub] at hx
    change (f x && g x) = b x
    rw [hfa x hx.1,hx.2,hgb x hx.1]
    rfl

theorem affine_xor_represent {α : Type} (cell : α → Prop)
    (f g a b : α → Bool) (hfa : Represents cell f a)
    (hgb : Represents cell g b) :
    Represents cell (fun x => Bool.xor (f x) (g x)) (fun x => Bool.xor (a x) (b x)) := by
  intro x hx
  change Bool.xor (f x) (g x) = Bool.xor (a x) (b x)
  rw [hfa x hx,hgb x hx]

theorem refinement_partition {α : Type} (cell : α → Prop) (f : α → Bool) (x : α) :
    cell x ↔ ((cell x ∧ f x=false) ∨ (cell x ∧ f x=true)) := by
  cases h:f x <;> simp

-- Exactly the combined hidden gate refinement + observed answer budget.
theorem retained_dimension (r g o p codim : Nat)
    (hbudget : g+o+p ≤ r) (hcodim : codim ≤ g+o) :
    r+p ≤ 2*r-codim := by omega

theorem enough_private_minority (r d p : Nat)
    (hr : 2≤r) (hd : r+p≤d) : p<2^(d-2) := by
  have hp : p<2^p := by
    induction p with
    | zero => decide
    | succ p ih => rw [Nat.pow_succ];omega
  exact Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms affine_and_refine
#print axioms affine_xor_represent
#print axioms refinement_partition
#print axioms retained_dimension
#print axioms enough_private_minority
end ATG.C3091
