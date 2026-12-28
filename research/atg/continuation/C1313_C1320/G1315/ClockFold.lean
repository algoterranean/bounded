import PaperI

namespace G1315
open PaperI PaperI.Native

theorem hot_runs (t v : Nat) (hv : v ≤ t) :
    oneHot (t+1) v = List.replicate v false ++ [true] ++ List.replicate (t-v) false := by
  apply List.ext_getElem
  · simp [oneHot_length]
    omega
  · intro i h1 h2
    have hi : i < t+1 := by simpa [oneHot_length] using h1
    have he : (oneHot (t+1) v)[i] = decide (i=v) := by
      simp [oneHot,List.getElem_range]
    rw [he]
    by_cases hlt : i < v
    · rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_left (by simpa)]
      simp [Nat.ne_of_lt hlt]
    · by_cases heq : i=v
      · subst i
        rw [List.getElem_append_left (by simp)]
        rw [List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp [heq]

theorem capped_row_runs (b t i : Nat) (hb : 1 ≤ b) (ht : 1 ≤ t) :
    oneHot (t+1) (capped b t i) =
      List.replicate (min t (b^i)) false ++ [true] ++
      List.replicate (t-min t (b^i)) false := by
  rw [capped_eq b t i hb ht]
  exact hot_runs t _ (Nat.min_le_left _ _)

theorem checked_vals_exact_run (b t d : Nat) (vs : List Nat)
    (hb : 1 ≤ b) (ht : 1 ≤ t) (h : checkClockVals b t d vs = true) :
    ∀ i, i ≤ d → oneHot (t+1) (vs.getD i 0) =
      List.replicate (min t (b^i)) false ++ [true] ++
      List.replicate (t-min t (b^i)) false := by
  obtain ⟨_,h0,hs,_⟩ := (checkClockVals_exact b t d vs).mp h
  have hv : ∀ i, i ≤ d → vs.getD i 0 = capped b t i := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have hstep := hs i (by omega)
      change vs.getD (i+1) 0 = min t (b * vs.getD i 0) at hstep
      rw [hstep, capped, ih (by omega)]
  intro i hi
  rw [hv i hi]
  exact capped_row_runs b t i hb ht

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => iter f n (f x)

theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iter f (a+b) x = iter f a (iter f b x) := by
  induction b generalizing x with
  | zero => simp [iter]
  | succ b ih =>
    rw [Nat.add_succ, iter, iter, ih]

theorem periodic_after {α : Type} (f : α → α) (s p : Nat)
    (h : ∀ x, iter f (s+p) x = iter f s x) :
    ∀ k x, iter f (s+p+k) x = iter f (s+k) x := by
  intro k x
  calc
    iter f (s+p+k) x = iter f (s+p) (iter f k x) := iter_add f (s+p) k x
    _ = iter f s (iter f k x) := h _
    _ = iter f (s+k) x := (iter_add f s k x).symm

#print axioms hot_runs
#print axioms capped_row_runs
#print axioms iter_add
#print axioms periodic_after
#print axioms checked_vals_exact_run
end G1315
