import Std
namespace G1755
theorem priorExtraNotLower (j h b : Nat) (hb : j ≤ b) (hh : h < j) : h ≠ b := by omega
theorem nextExtraInvariant (j h r b : Nat) (hh : h ≤ r) (hr : r < j)
    (hb : r ≤ b) (old : Nat → Prop)
    (hold : ∀ x, old x → j ≤ x) :
    ∀ x, (old x ∨ x = b) → h ≤ x := by
  intro x hx
  cases hx with
  | inl ho => have := hold x ho; omega
  | inr he => omega
theorem firstRank (r : Nat) (acc : Nat → Prop)
    (hNo : ∀ h, h ≤ r → ¬ acc h) (hYes : acc (r+1)) :
    acc (r+1) ∧ ∀ h, h < r+1 → ¬ acc h := by
  exact ⟨hYes, fun h hh => hNo h (by omega)⟩
theorem cutoffDiagonal {B W S : Type} (le : B → B → Prop)
    (posE : B → W → Prop) (accE : B → B → S → Prop)
    (std : B → Prop) (b : B)
    (hNoPos : ∀ w, ¬ posE b w)
    (hComplete : (∀ w, ¬ posE b w) → ∃ h s, std h ∧ accE h b s)
    (hAbove : ∀ h, std h → le h b)
    (hPremature : ∀ h s, std h → le h b → ¬ accE h b s) : False := by
  obtain ⟨h,s,hs,ha⟩ := hComplete hNoPos
  exact hPremature h s hs (hAbove h hs) ha
end G1755
#print axioms G1755.priorExtraNotLower
#print axioms G1755.nextExtraInvariant
#print axioms G1755.firstRank
#print axioms G1755.cutoffDiagonal
