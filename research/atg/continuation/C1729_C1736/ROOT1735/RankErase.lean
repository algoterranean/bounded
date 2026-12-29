import Std
namespace ROOT1735

-- The cap paid by the raw input and security parameter accommodates the
-- geometric rank nonce, whatever external rank a static input reaches.
theorem nonce_cap (n ell j K : Nat)
    (h : n^j ≤ (n + ell + 2)^2) :
    n^(j*K) ≤ (n+ell+2)^(2*K) := by
  have h' := Nat.pow_le_pow_left h K
  simpa [Nat.pow_mul] using h'

theorem retained_component_lt (n K r : Nat)
    (hn : 2 ≤ n) (hK : 1 ≤ K) (hr : 1 ≤ r) :
    n^(K*(r-1)) < n^(K*r) := by
  apply Nat.pow_lt_pow_right (by omega : 1 < n)
  have hh : r-1 < r := by omega
  exact Nat.mul_lt_mul_of_pos_left hh (by omega)

-- A conflict promoted at a fixed rank increments the first changed
-- coordinate of the rank vector despite arbitrary resetting above it.
def lexBefore (a b : Nat → Nat) : Prop :=
  ∃ r : Nat, (∀ j, j < r → a j = b j) ∧ a r < b r

theorem rank_promotion_lex (a b : Nat → Nat) (r : Nat)
    (small : ∀ j, j < r → a j = b j)
    (promote : b r = a r + 1) : lexBefore a b := by
  exact ⟨r,small,by omega⟩

-- Global safety does not require locating the accepted token at the same
-- fixed external slot in every coordinate.
theorem conflict_scan_safety {F W C : Type}
    (Retained : F → Prop) (Val : F → W → Prop) (Acc : F → C → Prop)
    (allAcceptedInRetained : ∀ f c, Acc f c → Retained f)
    (noConflict : ∀ f w, Retained f → ¬ Val f w) :
    ∀ f c w, Acc f c → ¬ Val f w :=
  fun f c w hc => noConflict f w (allAcceptedInRetained f c hc)

#print axioms nonce_cap
#print axioms retained_component_lt
#print axioms rank_promotion_lex
#print axioms conflict_scan_safety
end ROOT1735
