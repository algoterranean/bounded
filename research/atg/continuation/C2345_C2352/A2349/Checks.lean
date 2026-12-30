import Std
namespace A2349

-- A single hard cutoff excludes every bounded description simultaneously.
theorem uniform_cutoff {P : Type} (Hit : Nat → P → Prop) (N m : Nat)
    (avoid : ∀ n ≥ N, ∀ p, ¬ Hit n p) (hm : N≤m) (p : P) :
    ¬ Hit m p := avoid m hm p

-- If all nonexceptional conflicts yield a forbidden bounded description,
-- they do not occur after the actual universal search cutoff.
theorem conflict_excluded {P : Type} (Conflict Exception : Nat → Prop)
    (Hit : Nat → P → Prop) (N : Nat)
    (avoid : ∀ n ≥ N, ∀ p, ¬ Hit n p)
    (transfer : ∀ n, Conflict n → ¬ Exception n → ∃ p, Hit n p)
    (m : Nat) (hm : N≤m) (hc : Conflict m) : Exception m := by
  classical
  by_cases he : Exception m
  · exact he
  · obtain ⟨p,hp⟩ := transfer m hc he
    exact False.elim (avoid m hm p hp)

theorem pcm_count_charge (early late N q : Nat)
    (he : early≤N) (hl : late≤q) : early+late≤N+q := by omega

-- The actual candidate only needs a genuine hit, not necessarily the
-- same assignment as the late challenge.
theorem decoded_cover {F W : Type} (Val : F → W → Prop)
    (Hit : F → Prop) (f : F) (w : W)
    (cover : Val f w → Hit f) (noHit : ¬ Hit f) : ¬ Val f w :=
  fun hw => noHit (cover hw)

theorem repeat_yes {W : Type} (Val : W → Prop)
    (w : W) (h : Val w) : ∀ _challenge : W, ∃ a, Val a :=
  fun _ => ⟨w,h⟩

-- Polynomial overhead preserves a strict exponent gap in log work.
theorem exponent_budget (small large overhead : Nat)
    (h : small+overhead≤large) : small≤large := by omega

#print axioms uniform_cutoff
#print axioms conflict_excluded
#print axioms pcm_count_charge
#print axioms decoded_cover
#print axioms repeat_yes
#print axioms exponent_budget
end A2349
