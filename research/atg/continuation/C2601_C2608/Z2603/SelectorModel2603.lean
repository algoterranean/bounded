import Std

namespace SelectorModel2603
/-- Actual old-label query witness transfers because its chosen witness
is in the hull; universal reflection is its negation. -/
theorem witness_reflection {M : Type} (H : M → Prop)
    (P : M → M → Prop) (witness : M → M)
    (closed : ∀ x, H x → H (witness x))
    (correct : ∀ x, (∃ y,P x y) → P x (witness x))
    (x : M) (hx : H x) :
    (∃ y,P x y) ↔ ∃ y,H y ∧ P x y := by
  constructor
  · intro h
    exact ⟨witness x,closed x hx,correct x h⟩
  · rintro ⟨y,_,hy⟩
    exact ⟨y,hy⟩

/-- Select one actual mixed sign boundary in the ambient structure.
No assumption of induction in the hull or union of hulls. -/
theorem boundary_closed_PIND {M : Type} (H P : M → Prop)
    (half : M → M) (z : M) (_hz : H z)
    (boundary : M → M)
    (ambient : ∀ x,P z → ¬ P x →
      P (half (boundary x)) ∧ ¬ P (boundary x))
    (closedHalf : ∀ x,H x → H (half x))
    (closedBoundary : ∀ x,H x → H (boundary x))
    (base : P z)
    (step : ∀ x,H x → H (half x) → P (half x) → P x) :
    ∀ x,H x → P x := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  have hb := ambient x base hn
  exact hb.2 (step (boundary x) (closedBoundary x hx)
    (closedHalf _ (closedBoundary x hx)) hb.1)

/-- Exact signed-tail equivalence for a witnessed hull; this is not
a substitute proof system, Proof is instantiated by original EF verifier. -/
theorem tail_iff_ambient_avoidance {M : Type} (H : M → Prop)
    (large valid : M → Prop) (Falsifier Proof : M → M → Prop)
    (signedReflection : ∀ f,H f → (∃ p,Falsifier f p ∨ Proof f p) →
      ∃ p,H p ∧ (Falsifier f p ∨ Proof f p)) :
    (∀ f,H f → large f → valid f →
      ∃ p,H p ∧ (Falsifier f p ∨ Proof f p)) ↔
      (∀ f,H f → large f → valid f →
        ¬ (¬∃ p,Falsifier f p ∨ Proof f p)) := by
  classical
  constructor
  · intro h f hf hl hv hn
    obtain ⟨p,_,hp⟩ := h f hf hl hv
    exact hn ⟨p,hp⟩
  · intro h f hf hl hv
    apply signedReflection f hf
    exact Classical.not_not.mp (h f hf hl hv)

/-- A paid complete search returning any ambient hard object would
introduce it in the tail hull, contradicting avoidance. -/
theorem paid_search_excludes_hard {M : Type} (H Hard : M → Prop)
    (Search : M → M → M) (p n : M)
    (hp : H p) (hn : H n)
    (closed : ∀ x y,H x → H y → H (Search x y))
    (complete : (∃ f, Hard f) → Hard (Search p n))
    (tailAvoid : ∀ f,H f → ¬ Hard f) : ¬ ∃ f,Hard f := by
  intro h
  exact tailAvoid _ (closed _ _ hp hn) (complete h)

#print axioms witness_reflection
#print axioms boundary_closed_PIND
#print axioms tail_iff_ambient_avoidance
#print axioms paid_search_excludes_hard
end SelectorModel2603
