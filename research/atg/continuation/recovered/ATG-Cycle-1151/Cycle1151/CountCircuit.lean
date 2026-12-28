import Std
namespace Cycle1151

/-- Exact count of satisfying Boolean completions of a prefix. -/
def count (V : List Bool → Bool) (p : List Bool) : Nat → Nat
  | 0 => if V p then 1 else 0
  | n+1 => count V (p++[false]) n + count V (p++[true]) n

theorem count_bound (V : List Bool → Bool) (p : List Bool) (n : Nat) :
    count V p n ≤ 2^n := by
  induction n generalizing p with
  | zero => unfold count; cases V p <;> decide
  | succ n ih =>
    simp only [count, Nat.pow_succ]
    have h0 := ih (p++[false])
    have h1 := ih (p++[true])
    omega

theorem count_positive (V : List Bool → Bool) (p : List Bool) (n : Nat) :
    0 < count V p n ↔ ∃ ys : List Bool, ys.length = n ∧ V (p++ys) = true := by
  induction n generalizing p with
  | zero =>
    simp [count]
    cases h : V p <;> simp [h]
  | succ n ih =>
    constructor
    · intro h
      simp only [count] at h
      have hs : 0 < count V (p++[false]) n ∨ 0 < count V (p++[true]) n := by omega
      rcases hs with h0|h1
      · obtain ⟨ys,hl,hv⟩ := (ih (p++[false])).mp h0
        exact ⟨false::ys, by simp [hl], by simpa [List.append_assoc] using hv⟩
      · obtain ⟨ys,hl,hv⟩ := (ih (p++[true])).mp h1
        exact ⟨true::ys, by simp [hl], by simpa [List.append_assoc] using hv⟩
    · rintro ⟨ys,hl,hv⟩
      cases ys with
      | nil => simp at hl
      | cons b rest =>
        have hr : rest.length=n := by simp at hl; omega
        have hval : V ((p++[b])++rest)=true := by simpa [List.append_assoc] using hv
        have ht := (ih (p++[b])).mpr ⟨rest,hr,hval⟩
        cases b <;> simp only [count] <;> omega

/-- A modular circuit family whose recurrence and boundary are certified
computes the exact count modulo q; its coefficients need not be extracted. -/
theorem recurrence_certifies (q : Nat) (V : List Bool → Bool)
    (C : List Bool → Nat → Nat)
    (base : ∀ p, C p 0 % q = (if V p then 1 else 0) % q)
    (step : ∀ p n, C p (n+1) % q = (C (p++[false]) n + C (p++[true]) n) % q)
    (p : List Bool) (n : Nat) :
    C p n % q = count V p n % q := by
  induction n generalizing p with
  | zero => exact base p
  | succ n ih =>
    rw [step]
    simp only [count]
    rw [Nat.add_mod (C (p++[false]) n) (C (p++[true]) n) q,
        ih (p++[false]), ih (p++[true])]
    exact (Nat.add_mod _ _ _).symm

theorem large_modulus_decides (q : Nat) (V : List Bool → Bool)
    (C : List Bool → Nat → Nat)
    (base : ∀ p, C p 0 % q = (if V p then 1 else 0) % q)
    (step : ∀ p n, C p (n+1) % q = (C (p++[false]) n + C (p++[true]) n) % q)
    (p : List Bool) (n : Nat) (hq : 2^n < q) :
    C p n % q ≠ 0 ↔ ∃ ys : List Bool, ys.length = n ∧ V (p++ys) = true := by
  rw [recurrence_certifies q V C base step p n]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (count_bound V p n) hq)]
  exact (Nat.pos_iff_ne_zero.symm.trans (count_positive V p n))

theorem power_two_modulus_decides (V : List Bool → Bool)
    (C : List Bool → Nat → Nat) (p : List Bool) (n : Nat)
    (base : ∀ u, C u 0 % (2^(n+1)) = (if V u then 1 else 0) % (2^(n+1)))
    (step : ∀ u k, C u (k+1) % (2^(n+1)) =
      (C (u++[false]) k + C (u++[true]) k) % (2^(n+1))) :
    C p n % (2^(n+1)) ≠ 0 ↔ ∃ ys : List Bool, ys.length = n ∧ V (p++ys) = true := by
  apply large_modulus_decides _ V C base step p n
  rw [Nat.pow_succ]
  have hp : 0 < 2^n := Nat.pow_pos (by decide)
  omega

/-- The algebraic prefix selector is formal, not just on Boolean prefix values. -/
theorem mask_fixed (a y : Int) : (1*a+(1-1)*y = a) ∧ (1-1*y = 1-y) := by omega
theorem mask_free (a y : Int) : (0*a+(1-0)*y = y) ∧ (1-0*y = 1) := by omega
theorem mask_fixed_boolean_sum (f : Int → Int) :
    (1-(0:Int))*f 0+(1-(1:Int))*f 1 = f 0 := by simp

/-- One literal-absence factor is always a bit on Boolean parameters. -/
theorem clause_factors_bit (p n x : Int)
    (hp : p=0 ∨ p=1) (hn : n=0 ∨ n=1) (hx : x=0 ∨ x=1) :
    ((1-p*x)*(1-n*(1-x)) = 0 ∨ (1-p*x)*(1-n*(1-x)) = 1) := by
  rcases hp with rfl|rfl <;> rcases hn with rfl|rfl <;> rcases hx with rfl|rfl <;> decide

#print axioms count_bound
#print axioms count_positive
#print axioms recurrence_certifies
#print axioms large_modulus_decides
#print axioms power_two_modulus_decides
#print axioms mask_fixed
#print axioms mask_free
#print axioms mask_fixed_boolean_sum
#print axioms clause_factors_bit
end Cycle1151
