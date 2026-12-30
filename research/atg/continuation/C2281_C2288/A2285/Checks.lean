import Std
namespace A2285
theorem lex_promote (pre base old new : Nat) (hold : old < base) :
 pre*(2*base)+old < pre*(2*base)+base+new := by omega
theorem finite_increase (r : Nat → Nat) (n bound : Nat)
 (h : ∀ i, i<n → r i < r (i+1)) (hb : r n < bound) : n < bound := by
 have aux : ∀ i, i ≤ n → i ≤ r i := by
  intro i
  induction i with
  | zero => intro _; omega
  | succ i ih =>
   intro hi
   have a := ih (by omega : i ≤ n)
   have b := h i (by omega : i<n)
   omega
 exact Nat.lt_of_le_of_lt (aux n (Nat.le_refl n)) hb
def walk {S A : Type} (step : S → A → S) (s : S) : List A → List S
 | [] => [s]
 | a::as => s :: walk step (step s a) as
def agrees {S A : Type} (step step' : S → A → S) (s : S) : List A → Prop
 | [] => True
 | a::as => step s a = step' s a ∧ agrees step step' (step s a) as
theorem stable_walk {S A : Type} (step step' : S → A → S) (s : S) (xs : List A)
 (h : agrees step step' s xs) : walk step s xs = walk step' s xs := by
 induction xs generalizing s with
 | nil => rfl
 | cons a as ih =>
  have hh : step s a = step' s a ∧ agrees step step' (step s a) as := h
  simp only [walk]
  rw [←hh.1, ih (step s a) hh.2]
theorem retained_witness {F W : Type} (Val : F → W → Prop)
 (oldKey newKey : F) (w : W) (he : oldKey=newKey) (hw : Val oldKey w) : Val newKey w := by
 rw [←he]
 exact hw
theorem duplicate_promote {F W : Type} (key : Nat → F) (Val : F → W → Prop)
 (i j : Nat) (w : W) (same : key i=key j) (hw : Val (key j) w) :
 Val (key i) w := by
 rw [same]
 exact hw
theorem scheduled_no {W : Type} (Val Q : W → Prop) (hOmit : ∀ w, ¬ Val w)
 (hq : ∀ w, ¬ Val w → Q w) : ∀ w, Q w := fun w => hq w (hOmit w)
#print axioms lex_promote
#print axioms finite_increase
#print axioms stable_walk
#print axioms retained_witness
#print axioms duplicate_promote
#print axioms scheduled_no
end A2285
