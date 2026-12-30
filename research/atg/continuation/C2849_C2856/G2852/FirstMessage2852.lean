import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
namespace ATG.FirstMessage2852
open scoped BigOperators

-- Exact first-round contraction of any actual Boolean arithmetization f.
theorem first_message {R : Type*} [CommRing R] {X : Type*}
    (s : Finset X) (f : X → R) (z : R) :
    (∑ x ∈ s,z*(1-z)*f x) = (∑ x ∈ s,f x)*z*(1-z) := by
  rw [← Finset.mul_sum]
  ring

-- Exact three-distinct-variable padding: Boolean assignments to u,v select
-- exactly one clause whose truth value is t; other factors equal one.
def lit {R : Type*} [Ring R] (b : Bool) (x : R) : R := if b then x else 1-x
def clause {R : Type*} [Ring R] (x y z : R) : R := 1-(1-x)*(1-y)*(1-z)
def padded {R : Type*} [CommRing R] (t u v : R) : R :=
  clause t u v * clause t u (1-v) * clause t (1-u) v * clause t (1-u) (1-v)
theorem padded_bool {R : Type*} [CommRing R] (t : R) (u v : Bool) :
    padded t (if u then 1 else 0) (if v then 1 else 0) = t := by
  cases u <;> cases v <;> simp [padded,clause] <;> ring

theorem both_padded {R : Type*} [CommRing R] (t : R) (u v : Bool) :
    padded t (if u then 1 else 0) (if v then 1 else 0) *
    padded (1-t) (if u then 1 else 0) (if v then 1 else 0) = t*(1-t) := by
  rw [padded_bool,padded_bool]

-- Three samples over characteristic ≠2 determine each quadratic after
-- accounting for the fixed constant coefficient; exact coefficient recovery.
theorem quadratic_unique {R : Type*} [Field R] (h2 : (2:R) ≠ 0)
    (a b c d e f : R) (h0 : a=d) (h1 : a+b+c=d+e+f)
    (hm : a-b+c=d-e+f) : a=d ∧ b=e ∧ c=f := by
  have h := show (2:R)*(b-e)=0 by linear_combination h1-hm
  have hb : b=e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)
  exact ⟨h0,hb,by linear_combination h1-h0-hb⟩

-- Accepted wrong rounds: at most d challenges merge claims; every other
-- child still wrong with at most B accepts in a subtree of size P.
theorem branch_bound (q d bad B P : ℕ) (hbad : bad ≤ d) (hbq : bad ≤ q)
    (hB : B ≤ P) :
    bad*P+(q-bad)*B ≤ d*P+q*B := by
  have h1 := Nat.mul_le_mul_right P hbad
  have h2 := Nat.mul_le_mul_right B (Nat.sub_le q bad)
  omega

theorem branch_step (q d n a b : ℕ)
    (h : a ≤ d*q^n+q*b) (hb : b ≤ n*d*q^(n-1)) (hn : n ≠ 0) :
    a ≤ (n+1)*d*q^n := by
  have hb' := Nat.mul_le_mul_left q hb
  have hx : q*q^(n-1)=q^n := by
    have h : n-1+1=n := by omega
    calc
      q*q^(n-1) = q^(n-1+1) := by rw [pow_succ]; ring
      _ = q^n := by rw [h]
  calc
    a ≤ d*q^n+q*b := h
    _ ≤ d*q^n+q*(n*d*q^(n-1)) := Nat.add_le_add_left hb' _
    _ = (n+1)*d*q^n := by calc
      _ = d*q^n+n*d*(q*q^(n-1)) := by ring
      _ = _ := by rw [hx]; ring

theorem count_recovery (C p : ℕ) (h : C < p) : C % p = C := Nat.mod_eq_of_lt h
theorem padded_count_recovery (C p : ℕ) (h : 4*C < p) : (4*C % p)/4 = C := by
  rw [Nat.mod_eq_of_lt h]
  omega

#print axioms first_message
#print axioms padded_bool
#print axioms both_padded
#print axioms quadratic_unique
#print axioms branch_bound
#print axioms branch_step
#print axioms count_recovery
#print axioms padded_count_recovery
end ATG.FirstMessage2852
