import Std
namespace G2396

/-- Each row's finite support can have its own non-effective cutoff. -/
def EventuallyNot (p : Nat → Prop) : Prop := ∃ N, ∀ m, N ≤ m → ¬ p m

theorem finite_prefix_cutoff (p : Nat → Nat → Prop)
    (h : ∀ r, EventuallyNot (p r)) (j : Nat) :
    ∃ N, ∀ r m, r < j → N ≤ m → ¬ p r m := by
  induction j with
  | zero =>
    exact ⟨0,fun _ _ hr _ => False.elim (Nat.not_lt_zero _ hr)⟩
  | succ j ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := h j
    refine ⟨max N M,?_⟩
    intro r m hr hm
    have hj : r ≤ j := by omega
    rcases Nat.lt_or_eq_of_le hj with hlt|heq
    · exact hN r m hlt (Nat.le_trans (Nat.le_max_left N M) hm)
    · subst r
      exact hM m (Nat.le_trans (Nat.le_max_right N M) hm)

/-- The negative verifier checks all first-r witness routines. -/
def Accept {W : Type} (g : Nat → Nat → W) (T : Nat → Nat → Prop)
    (h : Nat → Nat → W) (V : W → W → Prop) (r m : Nat) (F : W) : Prop :=
  T r m ∧ F = g r m ∧ ∀ j, j ≤ r → ¬ V F (h j m)

theorem global_compatibility {W : Type}
    (g : Nat → Nat → W) (T : Nat → Nat → Prop)
    (h : Nat → Nat → W) (V : W → W → Prop)
    (safe : ∀ r j, EventuallyNot (fun m => T r m ∧ V (g r m) (h j m)))
    (j : Nat) :
    ∃ N, ∀ m F r, N ≤ m → Accept g T h V r m F → ¬ V F (h j m) := by
  obtain ⟨N,hN⟩ := finite_prefix_cutoff
    (fun r m => T r m ∧ V (g r m) (h j m)) (fun r => safe r j) j
  refine ⟨N,?_⟩
  intro m F r hm ha hv
  obtain ⟨ht,hr,guard⟩ := ha
  by_cases hj : j ≤ r
  · exact guard j hj hv
  · have hlt : r < j := by omega
    exact hN r m hlt hm ⟨ht,hr ▸ hv⟩

def Infinite (p : Nat → Prop) : Prop := ∀ N, ∃ m, N ≤ m ∧ p m

theorem negative_match_coverage {W : Type}
    (g : Nat → Nat → W) (T : Nat → Nat → Prop)
    (h : Nat → Nat → W) (V : W → W → Prop)
    (safe : ∀ r j, EventuallyNot (fun m => T r m ∧ V (g r m) (h j m)))
    (r : Nat) (S : Nat → Prop) (f : Nat → W)
    (matchInf : Infinite (fun m => S m ∧ T r m ∧ f m = g r m)) :
    Infinite (fun m => S m ∧ Accept g T h V r m (f m)) := by
  obtain ⟨N,hN⟩ := finite_prefix_cutoff
    (fun j m => T r m ∧ V (g r m) (h j m)) (safe r) (r+1)
  intro k
  obtain ⟨m,hm,hs,ht,he⟩ := matchInf (max k N)
  refine ⟨m,Nat.le_trans (Nat.le_max_left k N) hm,hs,ht,he,?_⟩
  intro j hj hv
  exact hN j m (by omega) (Nat.le_trans (Nat.le_max_right k N) hm)
    ⟨ht,he ▸ hv⟩

/-- A witness-preserving encoding transports a literal row, not merely SAT truth. -/
theorem witness_row_iff {X Y W Z : Type}
    (V : X → W → Prop) (V' : Y → Z → Prop) (k : X → Y)
    (f : X → W → Z)
    (hf : ∀ x w, V x w → V' (k x) (f x w))
    (invalid : Z) (hi : ∀ x, ¬ V' (k x) invalid)
    (x : X) (w : W) (v : Z)
    (ht : (V x w → v = f x w) ∧ (¬ V x w → v = invalid)) :
    V x w ↔ V' (k x) v := by
  constructor
  · intro h
    rw [ht.1 h]
    exact hf x w h
  · intro h
    by_cases hw : V x w
    · exact hw
    · rw [ht.2 hw] at h
      exact False.elim (hi x h)

/-- Selected finite positive/negative covers imply a common finite intersection. -/
theorem nested_prefix {S : Nat → Nat → Prop}
    (hn : ∀ i m, S (i+1) m → S i m) (a b m : Nat) (h : a ≤ b) :
    S b m → S a m := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    subst a
    exact id
  | succ b ih =>
    by_cases he : a = b+1
    · subst a; exact id
    · intro hm
      exact ih (by omega) (hn b m hm)

theorem row_subset_pullback {X Y W Z : Type} (V : X → W → Prop) (V' : Y → Z → Prop)
    (k : X → Y) (f : X → W → Z)
    (hf : ∀ x w, V x w → V' (k x) (f x w)) (x : X) (w : W) :
    V x w → V' (k x) (f x w) := hf x w

#print axioms row_subset_pullback
#print axioms finite_prefix_cutoff
#print axioms global_compatibility
#print axioms negative_match_coverage
#print axioms witness_row_iff
#print axioms nested_prefix
end G2396
