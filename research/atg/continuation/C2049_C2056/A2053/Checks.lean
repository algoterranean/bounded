import Std
namespace A2053
theorem propagate_true (v : Nat → Bool) (n : Nat)
 (h : ∀ i, i < n → v i = true → v (i+1) = true)
 (i k : Nat) (hik : i+k ≤ n) (hi : v i = true) : v (i+k) = true := by
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    have hle : i+k ≤ n := by omega
    have hlt : i+k < n := by omega
    have a := h (i+k) hlt (ih hle)
    simpa [Nat.add_assoc] using a
theorem copy_cycle_equal (v : Nat → Bool) (n : Nat)
 (h : ∀ i, i < n → v i = true → v (i+1) = true)
 (wrap : v n = v 0) (i : Nat) (hi : i ≤ n) : v i = v 0 := by
  cases hv : v 0 with
  | true =>
    have h0 := propagate_true v n h 0 i (by omega) hv
    simpa using h0
  | false =>
    cases hvi : v i with
    | false => rfl
    | true =>
      have hlast := propagate_true v n h i (n-i) (by omega) hvi
      have e : i + (n-i) = n := by omega
      rw [e,wrap,hv] at hlast
      contradiction
theorem prefix_fail_contradiction (v : Nat → Bool) (n : Nat)
 (start : v 0 = true)
 (h : ∀ i, i < n → v i = true → v (i+1) = true)
 (finish : v n = false) : False := by
  have t := propagate_true v n h 0 n (by omega) start
  simp only [Nat.zero_add, finish] at t
  contradiction
theorem positive_section_transport {F K A B : Type}
 (normalize : F → K) (decode : K → F)
 (VF : F → A → Prop) (VK : K → B → Prop)
 (lift : F → A → B) (pick : F → A)
 (inv : ∀ k, normalize (decode k) = k)
 (sound : ∀ f a, VF f a → VK (normalize f) (lift f a))
 (k : K) (h : VF (decode k) (pick (decode k))) :
 VK k (lift (decode k) (pick (decode k))) := by
  have a := sound (decode k) (pick (decode k)) h
  rw [inv k] at a
  exact a
#print axioms propagate_true
#print axioms copy_cycle_equal
#print axioms prefix_fail_contradiction
#print axioms positive_section_transport
end A2053
