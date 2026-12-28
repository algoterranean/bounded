import Lean
namespace ResourceFollowup.UniversalChoice
variable {C : Type}
def Valid (step : C → C) (initial : C) (r : Nat → C) (n : Nat) : Prop :=
  r 0 = initial ∧ ∀ i, i < n → r (i+1) = step (r i)
def FirstHalt (H : C → Prop) (r : Nat → C) (n : Nat) : Prop :=
  H (r n) ∧ ∀ i, i < n → ¬ H (r i)

theorem prefix_agreement (step : C → C) (initial : C) (r s : Nat → C) (n m : Nat)
    (hr : Valid step initial r n) (hs : Valid step initial s m) :
    ∀ k, k ≤ n → k ≤ m → r k = s k := by
  intro k
  induction k with
  | zero => intro _ _; exact hr.1.trans hs.1.symm
  | succ k ih =>
    intro hkn hkm
    rw [hr.2 k (by omega), hs.2 k (by omega), ih (by omega) (by omega)]

theorem first_halt_unique (step : C → C) (initial : C) (H : C → Prop)
    (r s : Nat → C) (n m : Nat)
    (hr : Valid step initial r n) (hs : Valid step initial s m)
    (ar : FirstHalt H r n) (as' : FirstHalt H s m) :
    n = m ∧ r n = s m := by
  have hnm : n ≤ m := by
    by_cases hn : n ≤ m
    · exact hn
    · have heq := prefix_agreement step initial r s n m hr hs m (by omega) (by omega)
      have hh : H (r m) := by rw [heq]; exact as'.1
      exact False.elim ((ar.2 m (by omega)) hh)
  have hmn : m ≤ n := by
    by_cases hm : m ≤ n
    · exact hm
    · have heq := prefix_agreement step initial r s n m hr hs n (by omega) (by omega)
      have hh : H (s n) := by rw [← heq]; exact ar.1
      exact False.elim ((as'.2 n (by omega)) hh)
  have hem : n = m := by omega
  subst m
  exact ⟨rfl, prefix_agreement step initial r s n n hr hs n (by omega) (by omega)⟩

def NoHalt (step : C → C) (initial : C) (H : C → Prop) : Prop :=
  ∀ r n, Valid step initial r n → ¬ FirstHalt H r n

def Guard (step : C → C) (initial : C) (H : C → Prop)
    (bit : C → Nat → Bool) (i : Nat) (b : Bool) : Prop :=
  ∀ r n, Valid step initial r n → FirstHalt H r n → bit (r n) i = b

theorem halt_certifies_guard (step : C → C) (initial : C) (H : C → Prop)
    (bit : C → Nat → Bool) (r : Nat → C) (n i : Nat) (b : Bool)
    (hr : Valid step initial r n) (ar : FirstHalt H r n)
    (hb : bit (r n) i = b) : Guard step initial H bit i b := by
  intro s m hs as'
  have heq := (first_halt_unique step initial H r s n m hr hs ar as').2
  rw [← heq]
  exact hb

theorem nohalt_implies_guard (step : C → C) (initial : C) (H : C → Prop)
    (bit : C → Nat → Bool) (i : Nat) (b : Bool)
    (h : NoHalt step initial H) : Guard step initial H bit i b := by
  intro r n hr ar
  exact False.elim (h r n hr ar)

theorem opposite_guards_nohalt (step : C → C) (initial : C) (H : C → Prop)
    (bit : C → Nat → Bool) (i : Nat)
    (h0 : Guard step initial H bit i false) (h1 : Guard step initial H bit i true) :
    NoHalt step initial H := by
  intro r n hr ar
  have a := h0 r n hr ar
  have b := h1 r n hr ar
  rw [a] at b
  contradiction

/-- Semantic core: any two distinct full profiles force the endpoint. -/
theorem disagree_profiles_nohalt (step : C → C) (initial : C) (H : C → Prop)
    (bit : C → Nat → Bool) (p q : Nat → Bool) (i : Nat)
    (hp : ∀ j, Guard step initial H bit j (p j))
    (hq : ∀ j, Guard step initial H bit j (q j))
    (hd : p i ≠ q i) : NoHalt step initial H := by
  intro r n hr ar
  exact hd ((hp i r n hr ar).symm.trans (hq i r n hr ar))

#print axioms prefix_agreement
#print axioms first_halt_unique
#print axioms halt_certifies_guard
#print axioms nohalt_implies_guard
#print axioms opposite_guards_nohalt
#print axioms disagree_profiles_nohalt
end ResourceFollowup.UniversalChoice
