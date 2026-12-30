import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Density2775

/-- Selecting the apparently denser branch loses at most twice the
estimation error versus actual parent density. -/
theorem estimated_choice (p p0 p1 h0 h1 e : ℝ)
    (split : 2*p=p0+p1) (err0 : |h0-p0|≤e) (err1 : |h1-p1|≤e)
    (choose : h1≤h0) : p-2*e≤p0 := by
  have a := (abs_le.mp err0).1
  have b := (abs_le.mp err0).2
  have c := (abs_le.mp err1).1
  have d := (abs_le.mp err1).2
  linarith

theorem estimated_choice_other (p p0 p1 h0 h1 e : ℝ)
    (split : 2*p=p0+p1) (err0 : |h0-p0|≤e) (err1 : |h1-p1|≤e)
    (choose : h0≤h1) : p-2*e≤p1 := by
  exact estimated_choice p p1 p0 h1 h0 e (by linarith) err1 err0 choose

/-- Iterate genuine density bound along a deterministic chosen path. -/
theorem path_bound (p : Nat → ℝ) (e : ℝ)
    (h : ∀ i, p i-2*e≤p (i+1)) : ∀ n : Nat, p 0-2*(n:ℝ)*e≤p n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n
    push_cast
    linarith

theorem terminal_hit (p : Nat → ℝ) (m : Nat) (e : ℝ)
    (h0 : 1/2 ≤ p 0) (h : ∀ i, p i-2*e≤p (i+1))
    (small : 2*(m:ℝ)*e≤1/4) (bit : p m=0 ∨ p m=1) : p m=1 := by
  have hp := path_bound p e h m
  rcases bit with hz|ho
  · linarith
  · exact ho

/-- An actual planted satisfying witness plus an observed failure of the
fixed candidate is a valid refuter certificate; no guessing answer. -/
theorem planted_refuter {Seed Formula Witness : Type} (F : Seed→Formula)
    (W : Seed→Witness) (Val : Formula→Witness→Prop) (Bad : Formula→Prop)
    (planted : ∀ r, Val (F r) (W r)) (r : Seed) (hit : Bad (F r)) :
    ∃ f w, Val f w ∧ Bad f := ⟨F r,W r,planted r,hit⟩

#print axioms estimated_choice
#print axioms estimated_choice_other
#print axioms path_bound
#print axioms terminal_hit
#print axioms planted_refuter
end Density2775
