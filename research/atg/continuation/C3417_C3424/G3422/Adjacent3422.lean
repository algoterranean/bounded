import Std.Tactic
namespace Adjacent3422

-- Sentinel 0 is true even when the witness set is empty.
def threshold (V : Nat → Prop) (m x : Nat) : Prop :=
  x=0 ∨ ∃ v, v<m ∧ V v ∧ x≤v+1

theorem thresholdAntitone (V : Nat → Prop) (m x y : Nat)
    (hxy : x≤y) (hy : threshold V m y) : threshold V m x := by
  rcases hy with rfl | ⟨v,hv,hgood,hbound⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨v,hv,hgood,by omega⟩

theorem terminalFalse (V : Nat → Prop) (m : Nat) :
    ¬threshold V m (m+1) := by
  rintro (h | ⟨v,hv,_,hb⟩) <;> omega

theorem zeroBoundary (V : Nat → Prop) (m : Nat)
    (h : ¬threshold V m 1) : ∀ v, v<m → ¬V v := by
  intro v hv hV
  exact h (Or.inr ⟨v,hv,hV,by omega⟩)

theorem boundaryMax (V : Nat → Prop) (m b : Nat)
    (hpos : threshold V m b) (hneg : ¬threshold V m (b+1)) (h0 : b≠0) :
    ∃ v, v<m ∧ V v ∧ b=v+1 ∧ ∀ w, w<m → V w → w≤v := by
  rcases hpos with h | ⟨v,hv,hV,hb⟩
  · exact False.elim (h0 h)
  · have ha : ¬b+1≤v+1 := fun h => hneg (Or.inr ⟨v,hv,hV,h⟩)
    refine ⟨v,hv,hV,by omega,?_⟩
    intro w hw hW
    have hn : ¬b+1≤w+1 := fun h=>hneg (Or.inr ⟨w,hw,hW,h⟩)
    omega

theorem maxBoundary (V : Nat → Prop) (m v : Nat)
    (hv : v<m) (hV : V v) (hmax : ∀ w, w<m → V w → w≤v) :
    threshold V m (v+1) ∧ ¬threshold V m (v+2) := by
  refine ⟨Or.inr ⟨v,hv,hV,by omega⟩,?_⟩
  rintro (h | ⟨w,hw,hW,hb⟩)
  · omega
  · have hm := hmax w hw hW
    omega

theorem greedyHighBit (V : Nat → Prop) (maximum cut : Nat)
    (hmax : ∀ x, V x → x≤maximum) (hhigh : ∃ x, V x ∧ cut≤x) :
    cut≤maximum := by
  obtain ⟨x,hV,hcut⟩ := hhigh
  exact Nat.le_trans hcut (hmax x hV)

theorem indOfSelector {α : Type} (zero : α) (succ sel : α → α)
    (T : α → Bool) (R : α → Prop) (hT : ∀ x, T x = true ↔ R x)
    (hsel : ∀ x, T zero = true → T x = false →
      T (sel x) = true ∧ T (succ (sel x)) = false)
    (h0 : R zero) (hstep : ∀ x, R x → R (succ x)) :
    ∀ x, R x := by
  intro x
  apply (hT x).mp
  cases h : T x
  · obtain ⟨hp,hc⟩:=hsel x ((hT zero).mpr h0) h
    have hc' := (hT (succ (sel x))).mpr (hstep _ ((hT _).mp hp))
    rw [hc] at hc'
    contradiction
  · rfl

#print axioms thresholdAntitone
#print axioms terminalFalse
#print axioms zeroBoundary
#print axioms boundaryMax
#print axioms maxBoundary
#print axioms greedyHighBit
#print axioms indOfSelector
end Adjacent3422
