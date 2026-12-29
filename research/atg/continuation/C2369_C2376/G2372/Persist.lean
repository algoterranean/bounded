import Std
namespace ATG.G2372

theorem higher_digit (p v x : Nat) :
    (p^v + p^(v+1)*x) % p^(v+1) = p^v % p^(v+1) := by
  rw [Nat.add_mod]
  simp

theorem sound_filter {A R : Type} [Zero R] (f : A → R)
    (Key : A → Prop) (sound : ∀ a, f a ≠ 0 → Key a)
    (h : ∃ a, f a ≠ 0) : ∃ a, Key a := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,sound a ha⟩

theorem influence_budget (base change tau final : Int)
    (hb : 2*tau≤base) (hc : change≤tau) (hf : base-change≤final) :
    tau≤final := by omega

theorem same_prefix_escape (i C : Nat) (h : C≤i) : ¬i<C := by omega

theorem prescribed_sound {A : Type} (F S : A → Prop) (a : A)
    (h : S a ∧ F a) : F a := h.2

theorem joint_density (s p c : Nat) (h : s≤p) :
    c*s≤c*p := Nat.mul_le_mul_left c h

#print axioms higher_digit
#print axioms sound_filter
#print axioms influence_budget
#print axioms same_prefix_escape
#print axioms prescribed_sound
#print axioms joint_density
end ATG.G2372
