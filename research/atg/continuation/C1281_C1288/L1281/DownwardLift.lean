import Std
namespace CycleL1281

inductive Reach {K : Type} (root : K → Prop) (edge : K → K → Prop) : K → Prop
  | base {x : K} : root x → Reach root edge x
  | step {x y : K} : Reach root edge x → edge x y → Reach root edge y

/-- A path of exact validated predecessor-to-target lifts transfers witness
    existence from a finite seed (finiteness is only needed by the algorithm). -/
theorem reachable_valid {K W : Type}
    (valid : K → W → Prop) (root : K → Prop) (edge : K → K → Prop)
    (seed : ∀ x, root x → ∃ w, valid x w)
    (lift : K → K → W → W)
    (sound : ∀ x y w, edge x y → valid x w → valid y (lift x y w))
    (y : K) (hy : Reach root edge y) : ∃ w, valid y w := by
  induction hy with
  | base h => exact seed _ h
  | step hreach hedge ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨lift _ _ w, sound _ _ w hedge hw⟩

/-- On naturals with strictly increasing edges, any finite reachable path
    has predecessor ranks strictly below its target. -/
theorem step_up_rank (edge : Nat → Nat → Prop)
    (strict : ∀ x y, edge x y → x < y) {x y : Nat}
    (h : edge x y) : x < y := strict _ _ h

/-- A universal witness lift for every miss, together with genuine success
    from the first algorithm, gives full SAT-search correctness. This finite
    logic is separate from a polynomial resource bound and P≠NP. -/
theorem composite_success {K W : Type}
    (valid : K → W → Prop) (A : K → Option W) (L : K → W)
    (A_sound : ∀ x w, A x = some w → valid x w)
    (fill : ∀ x, (∃ w, valid x w) → A x = none → valid x (L x))
    (x : K) (hx : ∃ w, valid x w) :
    valid x (Option.getD (A x) (L x)) := by
  cases he : A x with
  | none => simpa [he] using fill x hx he
  | some w => simpa [he] using A_sound x w he

#print axioms reachable_valid
#print axioms step_up_rank
#print axioms composite_success
end CycleL1281
