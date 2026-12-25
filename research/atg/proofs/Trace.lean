import Std
namespace TrackA

-- An endpoint and a strictly later rejection both fit the native clock.
theorem trie_clock (n h k : Nat) (long : h < n) (layers : k ≤ h*h) :
    h+2+k < h+3+k ∧ h+3+k < (n+2)*(n+2) := by
  have le := Nat.mul_le_mul (show h+3 ≤ n+2 by omega) (show h+3 ≤ n+2 by omega)
  rw [Nat.add_mul, Nat.mul_add h, Nat.mul_add 3] at le
  omega

-- At a first touch all earlier intervals have already been displayed.
theorem prefix_display (n a b p : Nat) (hit : a ≤ n+1)
    (earlier : b < a) (tailBound : a ≤ n+1 → b ≤ p) :
    b ≤ n+1 ∧ b ≤ p := by
  constructor
  · omega
  · exact tailBound hit

-- Step in the distance argument for the latest member of any subset.
theorem fresh_sum (dist err wt H : Nat) (far : H < dist)
    (triangle : dist ≤ wt + err) (budget : 2*err ≤ H) :
    H < 2*wt := by omega

-- Abstract logic only. Succ is a full trace with the success property.
theorem trace_equiv {Y Z : Type} (good : Y → Prop) (trace succ : Y → Z → Prop)
    (total : ∀ y, good y → ∃ z, trace y z)
    (det : ∀ y z w, trace y z → succ y w → succ y z) :
    (∃ y, good y ∧ ∀ z, ¬ succ y z) ↔
    (∃ y z, good y ∧ trace y z ∧ ¬ succ y z) := by
  constructor
  · rintro ⟨y,g,h⟩
    obtain ⟨z,t⟩ := total y g
    exact ⟨y,z,g,t,h z⟩
  · rintro ⟨y,z,g,t,h⟩
    exact ⟨y,g,fun w s => h (det y z w t s)⟩

#print axioms trie_clock
#print axioms prefix_display
#print axioms fresh_sum
#print axioms trace_equiv
end TrackA
