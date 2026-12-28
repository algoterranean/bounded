import Lean
namespace Projection1117

variable {X Z W C H A : Type}
def helped (B : X → Nat) (len : H → Nat) (c : Nat)
  (G : X → Z → Prop) (V : X → Z → W → Prop) (VA : X → A → Prop) : Prop :=
  ∃ T : X → Z → W → H → A,
    ∀ x z w, G x z → V x z w →
      ∃ h, len h ≤ c * B x ∧ VA x (T x z w h)

def projectedHelped (B : X → Nat) (len : H → Nat) (c : Nat)
  (E : X → C → Prop) (VA : X → A → Prop) : Prop :=
  ∃ T : X → C → H → A, ∀ x u, E x u →
    ∃ h, len h ≤ c * B x ∧ VA x (T x u h)

theorem project_forward {B : X → Nat} {len : H → Nat} {c : Nat}
    {G : X → Z → Prop} {V : X → Z → W → Prop} {E : X → C → Prop}
    {VA : X → A → Prop}
    (P : X → C → Z × W)
    (sound : ∀ x u, E x u → G x (P x u).1 ∧ V x (P x u).1 (P x u).2)
    (hr : helped B len c G V VA) : projectedHelped B len c E VA := by
  obtain ⟨T, ht⟩ := hr
  refine ⟨fun x u h => T x (P x u).1 (P x u).2 h, ?_⟩
  intro x u hu
  exact ht x (P x u).1 (P x u).2 (sound x u hu).1 (sound x u hu).2

theorem project_backward {B : X → Nat} {len : H → Nat} {c : Nat}
    {G : X → Z → Prop} {V : X → Z → W → Prop} {E : X → C → Prop}
    {VA : X → A → Prop}
    (J : X → Z → W → C)
    (complete : ∀ x z w, G x z → V x z w → E x (J x z w))
    (hr : projectedHelped B len c E VA) : helped B len c G V VA := by
  obtain ⟨T, ht⟩ := hr
  exact ⟨fun x z w h => T x (J x z w) h,
    fun x z w hg hv => ht x (J x z w) (complete x z w hg hv)⟩

theorem exact_projection {B : X → Nat} {len : H → Nat} {c : Nat}
    {G : X → Z → Prop} {V : X → Z → W → Prop} {E : X → C → Prop}
    {VA : X → A → Prop}
    (P : X → C → Z × W) (J : X → Z → W → C)
    (sound : ∀ x u, E x u → G x (P x u).1 ∧ V x (P x u).1 (P x u).2)
    (complete : ∀ x z w, G x z → V x z w → E x (J x z w)) :
    helped B len c G V VA ↔ projectedHelped B len c E VA :=
  ⟨project_forward P sound, project_backward J complete⟩

-- The abstract neighborhood condition; actual compactness is external.
theorem closure_projection {I : Type} (trueGuard hasOldPoint projPositive : I → Prop)
    (bridge : ∀ i, trueGuard i → (hasOldPoint i ↔ projPositive i)) :
    (∀ i, trueGuard i → hasOldPoint i) ↔
    (∀ i, trueGuard i → projPositive i) := by
  constructor
  · intro h i hi; exact (bridge i hi).mp (h i hi)
  · intro h i hi; exact (bridge i hi).mpr (h i hi)

theorem escaping_iff {I : Type} (G P R : I → Prop)
    (negative_iff : ∀ i, G i → (R i ↔ ¬P i)) :
    (∀ i, G i → P i) ↔ ¬∃ i, G i ∧ R i := by
  classical
  constructor
  · intro h ⟨i, hi, hr⟩; exact ((negative_iff i hi).mp hr) (h i hi)
  · intro h i hi
    apply Classical.byContradiction
    intro hn
    exact h ⟨i, hi, (negative_iff i hi).mpr hn⟩

theorem density_from_preservation {I : Type} (nonempty projectedPos oldPoint : I → Prop)
    (conservative : ∀ i, nonempty i → projectedPos i)
    (extract : ∀ i, projectedPos i → oldPoint i) :
    ∀ i, nonempty i → oldPoint i :=
  fun i hi => extract i (conservative i hi)

theorem density_obstruction {I : Type} (nonempty oldPoint : I → Prop)
    (i : I) (hi : nonempty i) (no : ¬oldPoint i) :
    ¬∀ j, nonempty j → oldPoint j :=
  fun h => no (h i hi)

theorem exclude_finite {I : Type} (pred : I → Prop) (chosen : List I)
    (h : ∃ a, pred a ∧ a ∉ chosen) : ∃ a, pred a ∧ ∀ b ∈ chosen, a ≠ b := by
  obtain ⟨a, ha, hn⟩ := h
  exact ⟨a, ha, fun b hb he => hn (he ▸ hb)⟩

theorem flipped_label_wrong (b : Bool) : (!b) ≠ b := by cases b <;> decide

#print axioms project_forward
#print axioms project_backward
#print axioms exact_projection
#print axioms closure_projection
#print axioms escaping_iff
#print axioms density_from_preservation
#print axioms density_obstruction
#print axioms exclude_finite
#print axioms flipped_label_wrong
end Projection1117
