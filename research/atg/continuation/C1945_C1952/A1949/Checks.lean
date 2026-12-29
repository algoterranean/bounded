import Std
namespace A1949

theorem reserveBound (issued distinct : Nat) (h : issued < distinct) : ¬ distinct ≤ issued :=
  Nat.not_le_of_lt h

theorem memoAdmissible (newGuard oldWidth : Nat) (recorded : Prop)
    (checked : recorded) : recorded ∨ newGuard ≤ oldWidth := Or.inl checked

theorem distinctMissing {α : Type} (signed : α → Prop) (x : α) (h : ¬ signed x)
    (accepted : α → Prop) (confine : ∀ z, accepted z → signed z) : ¬ accepted x :=
  fun hx => h (confine x hx)

theorem directSafe {α : Type} (witness : α → Prop) (scan : List α)
    (complete : ∀ x, witness x → x ∈ scan)
    (reject : ∀ x, x ∈ scan → ¬ witness x) : ∀ x, ¬ witness x :=
  fun x hx => reject x (complete x hx) hx

theorem boundCompose (len n capK paid : Nat) (hl : len ≤ n^capK) (h : n ≤ paid) :
    len ≤ paid^capK := Nat.le_trans hl (Nat.pow_le_pow_left h capK)

#print axioms directSafe
#print axioms distinctMissing
#print axioms boundCompose
end A1949
