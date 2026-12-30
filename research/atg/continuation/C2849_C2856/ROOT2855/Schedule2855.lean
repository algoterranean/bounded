import Std
namespace Schedule2855

def grow (H : Nat → Nat) (s : Nat) : Nat → Nat
 | 0 => s
 | r+1 => H (grow H s r)

theorem grow_mono (H : Nat → Nat) (s : Nat)
    (h : ∀ x, x ≤ H x) : ∀ i r : Nat, i≤r → grow H s i ≤ grow H s r := by
  intro i r
  induction r with
  | zero =>
    intro hi
    have he : i=0 := by omega
    rw [he]
    exact Nat.le_refl _
  | succ r ih =>
    intro hi
    by_cases hh : i≤r
    · exact Nat.le_trans (ih hh) (h _)
    · have he : i=r+1 := by omega
      rw [he]
      exact Nat.le_refl _

theorem bounded_previous_regeneration (H actual : Nat→Nat) (s r : Nat)
    (hm : ∀ x y, x≤y → H x≤H y)
    (base : actual 0 ≤ s)
    (next : ∀ i, i<r → actual (i+1) ≤ H (actual i)) :
    ∀ i, i≤r → actual i≤grow H s i := by
  intro i
  induction i with
  | zero => intro _; exact base
  | succ i ih =>
    intro hi
    exact Nat.le_trans (next i (by omega)) (hm _ _ (ih (by omega)))

theorem log_bound_all_clock (H actual : Nat→Nat) (s r d : Nat)
    (hm : ∀ x y, x≤y → H x≤H y)
    (hg : ∀ x, x≤H x)
    (base : actual 0 ≤ s)
    (next : ∀ i, i<r → actual (i+1) ≤ H (actual i))
    (budget : grow H s r≤d) :
    ∀ i n, i≤r → 2^(actual i) ≤ (n+2)^d := by
  intro i n hi
  have h : actual i≤d :=
    Nat.le_trans (bounded_previous_regeneration H actual s r hm base next i hi)
      (Nat.le_trans (grow_mono H s hg i r hi) budget)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (Nat.pow_le_pow_left (by omega) d)

theorem strict_stage_dependency (i j : Nat) (h : j<i) : j+1≤i := by omega

#print axioms grow_mono
#print axioms bounded_previous_regeneration
#print axioms log_bound_all_clock
#print axioms strict_stage_dependency
end Schedule2855
