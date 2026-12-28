import Std
namespace L1677
theorem false_negative_forgery {F P : Type} (Val : F → Prop)
    (Accept : F → P → Prop) (f : F) (p : P)
    (hV : Val f) (ha : Accept f p) :
    ∃ q, Val f ∧ Accept f q := ⟨p,hV,ha⟩
theorem safe_failure_negative {F W : Type} (Val : F → W → Prop)
    (f : F) (a : W) (yes : Bool)
    (safe : yes=false → ¬Val f a)
    (fail : (yes=true ∧ ¬∃ w,Val f w) ∨ (yes=false ∧ Val f a)) :
    yes=true ∧ ¬∃ w,Val f w := by
  rcases fail with h|⟨hy,hv⟩
  · exact h
  · exact False.elim (safe hy hv)
theorem fresh_key {F : Type} (Val : F → Prop) (f g : F)
    (past : Val g) (now : ¬Val f) : f ≠ g := by
  intro h; exact now (h.symm ▸ past)
theorem budget_padding (c l N : Nat) (h : c*c*l≤N) (hc : 1≤c) : c*l≤N := by
  exact Nat.le_trans (by
    simpa [Nat.mul_assoc] using
      (Nat.mul_le_mul_right (c*l) hc)) h
#print axioms false_negative_forgery
#print axioms safe_failure_negative
#print axioms fresh_key
#print axioms budget_padding
end L1677
