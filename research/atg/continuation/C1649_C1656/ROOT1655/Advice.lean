import Std
namespace ROOT1655

theorem checked_portfolio {P W Z H : Type}
    (J : P → Z → Prop) (run : P → W → H → Z)
    (p : P) (w : W) (advs : List H)
    (cover : ∀ h, h ∈ advs → ¬ J p (run p w h)) :
    ¬ ∃ h, h ∈ advs ∧ J p (run p w h) := by
  rintro ⟨h,hm,hj⟩
  exact cover h hm hj

theorem byte_budget (cost : Nat → Nat) (b r : Nat)
    (initial : cost 0 = 0)
    (step : ∀ i, cost (i+1) ≤ cost i + b) :
    cost r ≤ r*b := by
  induction r with
  | zero => simp [initial]
  | succ r ih =>
      have hs := step r
      rw [Nat.succ_mul]
      omega

theorem protected_after_short_observation {H Z : Type}
    (Good : H → Prop) (J : Z → Prop) (dec : H → Z)
    (protect : ∀ h, Good h → ¬ J (dec h))
    (a : H) (ha : Good a) : ¬ J (dec a) := protect a ha

theorem bounded_blocks (d : Nat → Nat) (m r : Nat)
    (start : d 0=0) (step : ∀ i, d (i+1) ≤ d i+1) (hr : r<m) :
    d r<m := by
  have hb := byte_budget d 1 r start step
  omega

#print axioms checked_portfolio
#print axioms byte_budget
#print axioms protected_after_short_observation
#print axioms bounded_blocks
end ROOT1655
