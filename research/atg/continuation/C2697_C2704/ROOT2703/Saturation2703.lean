import Std
namespace Saturation2703

/-- Uniformly recognized support sets, indexed by externally fixed programs. -/
def covered (A : Nat → Nat → Prop) (k n : Nat) := ∃ i < k, A i n

/-- Greedy diagonal state. The selected current seed is not in any of the
    first k recognized support sets. A uniform decision procedure for
    A makes this a polynomial-time scan of unary seeds. -/
def counter (A : Nat → Nat → Prop) [DecidableRel A] : Nat → Nat
  | 0 => 0
  | n+1 => if (List.range (counter A n)).any (fun i => decide (A i n)) then
      counter A n else counter A n + 1

theorem counter_step (A : Nat → Nat → Prop) [DecidableRel A] (n : Nat) :
    counter A (n+1) = counter A n ∨ counter A (n+1) = counter A n+1 := by
  rw [counter]
  split <;> simp_all

theorem counter_mono (A : Nat → Nat → Prop) [DecidableRel A] {m n : Nat}
    (h : m ≤ n) : counter A m ≤ counter A n := by
  induction n with
  | zero =>
    have h0 : m = 0 := by omega
    exact h0 ▸ Nat.le_refl _
  | succ n ih =>
    by_cases hm : m ≤ n
    · have hi := ih hm
      rcases counter_step A n with h'|h' <;> omega
    · have : m = n+1 := by omega
      subst m; omega

theorem selected_avoids (A : Nat → Nat → Prop) [DecidableRel A] (n i : Nat)
    (h : counter A (n+1) > counter A n) (hi : i < counter A n) : ¬ A i n := by
  intro ha
  have hv : (List.range (counter A n)).any (fun j => decide (A j n)) = true := by
    simp only [List.any_eq_true]
    exact ⟨i, List.mem_range.mpr hi, by simp [ha]⟩
  simp [counter, hv] at h

theorem counter_unbounded (A : Nat → Nat → Prop) [DecidableRel A]
    (miss : ∀ k t, ∃ n ≥ t, ¬ covered A k n) :
    ∀ k, ∃ n, counter A n ≥ k := by
  intro k
  induction k with
  | zero => exact ⟨0, by omega⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨n,hn,hm⟩ := miss (k+1) t
    have hl := counter_mono A hn
    by_cases hlarge : counter A n ≥ k+1
    · exact ⟨n,hlarge⟩
    · have he : counter A n = k := by omega
      have hv : (List.range (counter A n)).any (fun i => decide (A i n)) = false := by
        apply Bool.eq_false_iff.mpr
        intro hv
        simp only [List.any_eq_true] at hv
        obtain ⟨i,hi,hA⟩ := hv
        exact hm ⟨i, by rw [he] at hi; have := List.mem_range.mp hi; omega,
          of_decide_eq_true hA⟩
      exact ⟨n+1, by rw [counter, hv, if_neg (by decide), he]; exact Nat.le_refl _⟩

theorem selected_unbounded (A : Nat → Nat → Prop) [DecidableRel A]
    (miss : ∀ k t, ∃ n ≥ t, ¬ covered A k n) :
    ∀ t, ∃ n ≥ t, counter A n < counter A (n+1) := by
  intro t
  obtain ⟨u,hu⟩ := counter_unbounded A miss (counter A t+1)
  have hut : t < u := by
    by_cases h : u ≤ t
    · have := counter_mono A h
      omega
    · omega
  have aux : ∀ v ≥ t, counter A v > counter A t →
      ∃ n ≥ t, counter A n < counter A (n+1) := by
    intro v; induction v with
    | zero =>
      intro h hv
      have h0 : t = 0 := by omega
      have he : counter A t = counter A 0 := congrArg (counter A) h0
      omega
    | succ v ih =>
      intro hvt hv
      by_cases h : v < t
      · have : v+1 = t := by omega
        rw [this] at hv; omega
      · rcases counter_step A v with hs|hs
        · exact ih (by omega) (by omega)
        · exact ⟨v, by omega, by omega⟩
  exact aux u (by omega) (by omega)

/-- Every fixed support meets the selected diagonal set only below one cutoff. -/
theorem selected_eventually_avoids (A : Nat → Nat → Prop) [DecidableRel A]
    (miss : ∀ k t, ∃ n ≥ t, ¬ covered A k n) (i : Nat) :
    ∃ t, ∀ n ≥ t, counter A n < counter A (n+1) → ¬ A i n := by
  obtain ⟨t,ht⟩ := counter_unbounded A miss (i+1)
  exact ⟨t, fun n hn hs => selected_avoids A n i hs (by have := counter_mono A hn; omega)⟩

/-- Finite-cover compactness purely at the predicate level. The mathematical
    application supplies uniform polynomial-time support membership. -/
theorem finite_cofinite_cover (A : Nat → Nat → Prop) [DecidableRel A]
    (dense : (∀ t, ∃ n ≥ t, counter A n < counter A (n+1)) →
      ∃ i, ∀ t, ∃ n ≥ t, counter A n < counter A (n+1) ∧ A i n) :
    ∃ k t, ∀ n ≥ t, covered A k n := by
  classical
  apply Classical.byContradiction
  intro h
  have miss : ∀ k t, ∃ n ≥ t, ¬ covered A k n := by
    intro k t
    apply Classical.byContradiction
    intro hm
    apply h
    refine ⟨k,t,?_⟩
    intro n hn
    apply Classical.byContradiction
    intro hc
    exact hm ⟨n,hn,hc⟩
  obtain ⟨i,hi⟩ := dense (selected_unbounded A miss)
  obtain ⟨t,ht⟩ := selected_eventually_avoids A miss i
  obtain ⟨n,hn,hs,ha⟩ := hi t
  exact ht n hn hs ha

/-- Residual lift/projection and eventual safety are all that is needed:
    no absolute semantic UNSAT claim. -/
theorem saturation_from_safe
    (Active : Nat → Prop) (R : Nat → List Bool → Prop)
    (F : Nat → List Bool) (Val : Nat → List Bool → Prop)
    (Missed : Nat → Prop) (h : Nat → List Bool)
    (recv : ∀ n, Active n → R n (F n))
    (lift : ∀ n, Active n → Missed n → Val n (h n))
    (safe : ∃ t, ∀ n ≥ t, R n (F n) → ¬ Val n (h n)) :
    ∃ t, ∀ n ≥ t, Active n → ¬ Missed n := by
  obtain ⟨t,ht⟩ := safe
  exact ⟨t,fun n hn ha hm => ht n hn (recv n ha) (lift n ha hm)⟩

theorem residual_safe_from_saturation
    (Active : Nat → Prop) (Val : Nat → Prop) (Missed : Nat → Prop)
    (project : ∀ n, Active n → Val n → Missed n)
    (sat : ∃ t, ∀ n ≥ t, Active n → ¬ Missed n) :
    ∃ t, ∀ n ≥ t, Active n → ¬ Val n := by
  obtain ⟨t,ht⟩ := sat
  exact ⟨t,fun n hn ha hv => ht n hn ha (project n ha hv)⟩

#print axioms counter_step
#print axioms counter_mono
#print axioms selected_avoids
#print axioms counter_unbounded
#print axioms selected_unbounded
#print axioms selected_eventually_avoids
#print axioms finite_cofinite_cover
#print axioms saturation_from_safe
#print axioms residual_safe_from_saturation
end Saturation2703
