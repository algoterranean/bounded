import Std
set_option autoImplicit false
namespace Cycle1172

-- Capped descriptor evaluation for any monotone expansive primitive.
theorem cap_apply (f : Nat → Nat) (mono : ∀ a b, a ≤ b → f a ≤ f b)
    (expansive : ∀ a, a ≤ f a) (cap x : Nat) :
    min cap (f (min cap x)) = min cap (f x) := by
  by_cases h : x ≤ cap
  · rw [Nat.min_eq_right h]
  · have h2 : cap ≤ x := by omega
    rw [Nat.min_eq_left h2, Nat.min_eq_left (expansive cap),
      Nat.min_eq_left (Nat.le_trans (expansive cap) (mono _ _ h2))]

def iterateN (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => f (iterateN f x n)

def capIterate (f : Nat → Nat) (cap x : Nat) : Nat → Nat
  | 0 => min cap x
  | n+1 => min cap (f (capIterate f cap x n))

theorem capIterate_exact (f : Nat → Nat) (mono : ∀ a b, a ≤ b → f a ≤ f b)
    (expansive : ∀ a, a ≤ f a) (cap x n : Nat) :
    capIterate f cap x n = min cap (iterateN f x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [capIterate,iterateN,ih,cap_apply f mono expansive]

def rise (x : Nat) : Nat := 2^(x*x)

theorem rise_mono (a b : Nat) (h : a ≤ b) : rise a ≤ rise b := by
  unfold rise
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul h h

theorem rise_expansive (a : Nat) : a ≤ rise a := by
  unfold rise
  by_cases h : a=0
  · simp [h]
  · have ha : a ≤ a*a := by
      calc
        a = a*1 := by simp
        _ ≤ a*a := Nat.mul_le_mul_left _ (by omega)
    have hp : ∀ n : Nat, n+1 ≤ 2^n := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [Nat.pow_succ]
        omega
    exact Nat.le_trans (Nat.le_of_succ_le (hp a)) (Nat.pow_le_pow_right (by decide) ha)

theorem cap_rise_exact (cap x n : Nat) :
    capIterate rise cap x n = min cap (iterateN rise x n) :=
  capIterate_exact rise rise_mono rise_expansive cap x n

-- For a finite standard list of actually attainable degrees, a maximum
-- is itself an attainable degree, not an unbounded numerical supremum.
theorem max_member (xs : List Nat) (h : xs ≠ []) :
    ∃ d, d ∈ xs ∧ ∀ a, a ∈ xs → a ≤ d := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hz : xs=[]
    · subst xs
      exact ⟨x,by simp,by simp⟩
    · obtain ⟨d,hd,hm⟩ := ih hz
      by_cases hh : x≤d
      · refine ⟨d,List.mem_cons_of_mem _ hd,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with he|he
        · simpa [he] using hh
        · exact hm a he
      · refine ⟨x,by simp,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with he|he
        · simp [he]
        · exact Nat.le_trans (hm a he) (by omega)

-- Finite-degree union, abstracting genuine clock padding.
theorem finite_tiers_global {F : Type} (term : Nat → F → Prop)
    (reachable : List Nat) (hn : reachable ≠ [])
    (hcover : ∀ f, ∃ d, d ∈ reachable ∧ term d f)
    (hpad : ∀ d D f, d ≤ D → term d f → term D f) :
    ∃ D, D ∈ reachable ∧ ∀ f, term D f := by
  obtain ⟨D,hD,hmax⟩ := max_member reachable hn
  refine ⟨D,hD,?_⟩
  intro f
  obtain ⟨d,hd,ht⟩ := hcover f
  exact hpad d D f (hmax d hd) ht

-- A capped clock once at its cap never leaves it.
theorem cap_fixed (b t : Nat) (hb : 1 ≤ b) : min t (b*t) = t := by
  have h : t ≤ b*t := by
    calc
      t = 1*t := by simp
      _ ≤ b*t := Nat.mul_le_mul_right _ hb
  exact Nat.min_eq_left h

#print axioms cap_apply
#print axioms capIterate_exact
#print axioms rise_mono
#print axioms rise_expansive
#print axioms cap_rise_exact
#print axioms max_member
#print axioms finite_tiers_global
#print axioms cap_fixed
end Cycle1172
