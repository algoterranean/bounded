import Std
namespace Refuter

theorem globally_safe {F Z C : Type}
    (Sat : F → Prop) (Miss : F → Z → Prop) (Acc : F → C → Prop)
    (proj : C → Z)
    (project : ∀ f c, Acc f c → Miss f (proj c))
    (sound : ∀ f z, Miss f z → ¬ Sat f) :
    ∀ f c, Acc f c → ¬ Sat f := by
  intro f c hc
  exact sound f (proj c) (project f c hc)

theorem no_unsafe {F Z C : Type}
    (Sat : F → Prop) (Unsafe : F → Z → Prop) (Acc : F → C → Prop)
    (safe : ∀ f c, Acc f c → ¬ Sat f)
    (sound : ∀ f z, Unsafe f z → Sat f ∧ ∃ c, Acc f c) :
    ∀ f z, ¬ Unsafe f z := by
  intro f z h
  obtain ⟨hs,c,hc⟩ := sound f z h
  exact safe f c hc hs

theorem no_short_miss {F Z C : Type}
    (Miss : F → Z → Prop) (Short : F → Z → Prop)
    (Acc : F → C → Prop) (Cap : F → C → Prop)
    (sound : ∀ f z, Miss f z → ¬ ∃ c, Acc f c ∧ Cap f c)
    (construct : ∀ f z, Miss f z → Short f z → ∃ c, Acc f c ∧ Cap f c) :
    ∀ f z, Miss f z → ¬ Short f z := by
  intro f z hm hs
  exact sound f z hm (construct f z hm hs)

theorem all_diagnostics_long {F Z : Type}
    (Miss Unsafe Short : F → Z → Prop)
    (noUnsafe : ∀ f z, ¬ Unsafe f z)
    (noShortMiss : ∀ f z, Miss f z → ¬ Short f z)
    (total : ∃ f z, Miss f z ∨ Unsafe f z) :
    ∃ f z, Miss f z ∧ ¬ Short f z := by
  obtain ⟨f,z,h⟩ := total
  cases h with
  | inl h => exact ⟨f,z,h,noShortMiss f z h⟩
  | inr h => exact False.elim (noUnsafe f z h)

theorem budget_power (a m k d r C L len : Nat)
    (ha : 1 ≤ a) (hL : L ≤ 3*a^m)
    (hrec : len ≤ C*L^k)
    (hconst : C*3^k ≤ a^r) (hexp : r + m*k ≤ d) :
    len ≤ a^d := by
  calc
    len ≤ C*L^k := hrec
    _ ≤ C*(3*a^m)^k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hL k)
    _ = (C*3^k)*a^(m*k) := by rw [Nat.mul_pow, Nat.mul_assoc, Nat.pow_mul]
    _ ≤ a^r*a^(m*k) := Nat.mul_le_mul_right _ hconst
    _ = a^(r+m*k) := (Nat.pow_add a r (m*k)).symm
    _ ≤ a^d := Nat.pow_le_pow_right ha hexp

#print axioms globally_safe
#print axioms no_unsafe
#print axioms no_short_miss
#print axioms all_diagnostics_long
#print axioms budget_power
end Refuter
