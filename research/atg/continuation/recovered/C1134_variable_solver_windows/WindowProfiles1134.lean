import Lean
namespace WindowProfiles1134

def iter (g : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => g (iter g k x)

theorem iter_succ (g : Nat → Nat) (k x : Nat) :
    iter g (k+1) x = g (iter g k x) := rfl

theorem iter_mono (g : Nat → Nat) (hg : ∀ a b, a ≤ b → g a ≤ g b)
    (k a b : Nat) (hab : a ≤ b) :
    iter g k a ≤ iter g k b := by
  induction k with
  | zero => exact hab
  | succ k ih => exact hg _ _ ih

theorem iter_increasing (g : Nat → Nat) (hg : ∀ a, a ≤ g a)
    (m j k : Nat) (hj : j ≤ k) :
    iter g j m ≤ iter g k m := by
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    subst j; exact Nat.le_refl _
  | succ k ih =>
    by_cases h : j = k+1
    · subst j; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (hg _)

-- Every externally supplied closed chain must contain the greedy orbit.
theorem orbit_minimal (g scale : Nat → Nat)
    (hg : ∀ a b, a ≤ b → g a ≤ g b)
    (hstep : ∀ j, g (scale j) ≤ scale (j+1))
    (m : Nat) (hstart : m ≤ scale 0) (k : Nat) :
    iter g k m ≤ scale k := by
  induction k with
  | zero => exact hstart
  | succ k ih => exact Nat.le_trans (hg _ _ ih) (hstep k)

theorem orbit_good_from_chain (g scale : Nat → Nat) (good : Nat → Prop)
    (hg : ∀ a b, a ≤ b → g a ≤ g b)
    (hstep : ∀ j, g (scale j) ≤ scale (j+1))
    (hgood : ∀ a b, a ≤ b → good b → good a)
    (m k : Nat) (hm : m ≤ scale 0) (hk : good (scale k)) :
    good (iter g k m) :=
  hgood _ _ (orbit_minimal g scale hg hstep m hm k) hk

theorem orbit_good_prefix (g : Nat → Nat) (good : Nat → Prop)
    (hg : ∀ a, a ≤ g a) (hgood : ∀ a b, a ≤ b → good b → good a)
    (m j k : Nat) (hjk : j ≤ k) (hk : good (iter g k m)) :
    good (iter g j m) :=
  hgood _ _ (iter_increasing g hg m j k hjk) hk

theorem orbit_from_uniform_bound (g : Nat → Nat) (need : Nat → Nat)
    (hg : ∀ a, need a ≤ g a) (m k : Nat) :
    need (iter g k m) ≤ iter g (k+1) m := hg _

-- Parameter rectangle is monotone in the base resource.
def Allowed (codeLength degree m : Nat) : Prop :=
  codeLength ≤ m ∧ 1 ≤ degree ∧ degree ≤ m

theorem allowed_mono (l d m m' : Nat) (hm : m ≤ m')
    (h : Allowed l d m) : Allowed l d m' :=
  ⟨Nat.le_trans h.1 hm, h.2.1, Nat.le_trans h.2.2 hm⟩

theorem allowed_max (l d M : Nat) (hd : 1 ≤ d) :
    Allowed l d (max M (max l d)) ∧ M ≤ max M (max l d) := by
  simp only [Allowed]
  omega

-- Coordinatewise candidate-counterexample domination is enough for
-- the failure of all candidate machines through one common horizon.
theorem common_bound {E : Type} (l : E → Nat)
    (bad : E → Nat → Nat → Prop) (f : E → Nat → Nat) (B : Nat → Nat)
    (hbad : ∀ e d, bad e d (f e d))
    (hbound : ∀ e d m, Allowed (l e) d m → f e d ≤ B m)
    (m : Nat) :
    ∀ e d, Allowed (l e) d m → ∃ n, n ≤ B m ∧ bad e d n := by
  intro e d h
  exact ⟨f e d, hbound e d m h, hbad e d⟩

def GoodPrefix {E : Type} (bad : E → Nat → Nat → Prop)
    (e : E) (d N : Nat) : Prop := ∀ n, n ≤ N → ¬ bad e d n

theorem good_prefix_down {E : Type} (bad : E → Nat → Nat → Prop)
    (e : E) (d n N : Nat) (h : n ≤ N) (hg : GoodPrefix bad e d N) :
    GoodPrefix bad e d n := by
  intro x hx; exact hg x (Nat.le_trans hx h)

theorem good_excludes_bounded_failure {E : Type} (bad : E → Nat → Nat → Prop)
    (e : E) (d N : Nat) (hgood : GoodPrefix bad e d N)
    (hbad : ∃ n, n ≤ N ∧ bad e d n) : False := by
  obtain ⟨n, hn, hb⟩ := hbad
  exact hgood n hn hb

-- An eventual no-window statement implies failure of all legal code,
-- degree pairs by choosing the rectangle after the claimed threshold.
theorem no_windows_all_bad {E : Type} (l : E → Nat)
    (bad : E → Nat → Nat → Prop) (B : Nat → Nat) (M : Nat)
    (h : ∀ m, M ≤ m → ∀ e d, Allowed (l e) d m →
       ∃ n, n ≤ B m ∧ bad e d n) :
    ∀ e d, 1 ≤ d → ∃ n, bad e d n := by
  intro e d hd
  obtain ⟨ha, hm⟩ := allowed_max (l e) d M hd
  obtain ⟨n, _, hn⟩ := h _ hm e d ha
  exact ⟨n, hn⟩

theorem no_windows_iff_bounded_failure {E : Type} (l : E → Nat)
    (bad : E → Nat → Nat → Prop) (B : Nat → Nat) (M : Nat) :
    (∀ m, M ≤ m → ¬ ∃ e d, Allowed (l e) d m ∧ GoodPrefix bad e d (B m)) ↔
    (∀ m, M ≤ m → ∀ e d, Allowed (l e) d m →
      ∃ n, n ≤ B m ∧ bad e d n) := by
  classical
  constructor
  · intro h m hm e d ha
    have hn : ¬GoodPrefix bad e d (B m) := by
      intro hg; exact h m hm ⟨e,d,ha,hg⟩
    apply Classical.byContradiction
    intro hnone
    apply hn
    intro n hnle hbad
    exact hnone ⟨n,hnle,hbad⟩
  · intro h m hm hx
    obtain ⟨e,d,ha,hg⟩ := hx
    exact good_excludes_bounded_failure bad e d _ hg (h m hm e d ha)

theorem polynomial_scale_power (m j C : Nat) :
    (m^j)^C = m^(j*C) := by rw [Nat.pow_mul]

theorem polynomial_scale_monotone (m j k : Nat) (hm : 1 ≤ m) (hjk : j ≤ k) :
    m^j ≤ m^k := Nat.pow_le_pow_right hm hjk

theorem trace_budget_from_components (q b n τ B : Nat)
    (hq : q ≤ B) (hb : b ≤ B) (hn : n ≤ B) (ht : τ ≤ B) :
    (q+2)*b+(τ+1)*(q+2+n+2+15*(τ+1))+1 ≤ 80*(B+1)^2+1 := by
  have h1 : (q+2)*b ≤ (2*(B+1))*(B+1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (τ+1)*(q+2+n+2+15*(τ+1)) ≤ (B+1)*(20*(B+1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.pow_succ, Nat.pow_one]
  have h3 : 2*(B+1)*(B+1) = 2*((B+1)*(B+1)) := by ac_rfl
  have h4 : (B+1)*(20*(B+1)) = 20*((B+1)*(B+1)) := by ac_rfl
  rw [h3] at h1
  rw [h4] at h2
  omega

theorem cap_bound (n d : Nat) : (n+2)^d ≤ 2^((n+2)*d) := by
  have hp : ∀ x : Nat, x < 2^x := by
    intro x; induction x with
    | zero => decide
    | succ x ih =>
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos x
      omega
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_of_lt (hp (n+2))) d

-- Clock validity by itself is not a small trace budget: for any
-- fixed C, at degree m>C, even the time m^m exceeds m^C.
theorem clock_can_exceed_budget (m C : Nat) (hm : 2 ≤ m) (hC : C < m) :
    m^C < (m+2)^m := by
  apply Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega : 1 < m) hC)
  exact Nat.pow_le_pow_left (by omega) m

#print axioms iter_succ
#print axioms iter_mono
#print axioms iter_increasing
#print axioms orbit_minimal
#print axioms orbit_good_from_chain
#print axioms orbit_good_prefix
#print axioms orbit_from_uniform_bound
#print axioms allowed_mono
#print axioms allowed_max
#print axioms common_bound
#print axioms good_prefix_down
#print axioms good_excludes_bounded_failure
#print axioms no_windows_all_bad
#print axioms no_windows_iff_bounded_failure
#print axioms polynomial_scale_power
#print axioms polynomial_scale_monotone
#print axioms trace_budget_from_components
#print axioms cap_bound
#print axioms clock_can_exceed_budget
end WindowProfiles1134
