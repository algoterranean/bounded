import Std
namespace Root1831

-- Monotone Boolean circuit on finite-index Boolean values, represented
-- here by subsets. The verified actual projection/lift is separate.
def Included {I : Type} (s t : I → Prop) := ∀ i, s i → t i

def High {I : Type} (p : I → Prop) (weight : I → Nat) (T : Nat) :=
  fun i => p i ∨ T < weight i

theorem low_cut_optimal {I : Type} (C : (I → Prop) → Prop)
    (mono : ∀ s t, Included s t → C s → C t)
    (p D : I → Prop) (wt : I → Nat) (T : Nat)
    (disjoint : ∀ i, p i → ¬D i)
    (low : ∀ i, D i → wt i ≤ T)
    (neg : ¬ C (fun i => ¬ D i)) :
    ¬ C (High p wt T) := by
  intro ht
  apply neg
  apply mono (High p wt T) (fun i => ¬D i) _ ht
  intro i hi hd
  rcases hi with hp | hw
  · exact disjoint i hp hd
  · exact (Nat.not_lt_of_ge (low i hd)) hw

theorem threshold_cover {I : Type} (C : (I → Prop) → Prop)
    (p : I → Prop) (wt : I → Nat) (T : Nat)
    (mon : ∀ s t, Included s t → C s → C t)
    (h : ¬ C (High p wt T)) :
    ¬ C (fun i => ¬ (¬p i ∧ wt i ≤ T)) := by
  intro hc
  apply h
  apply mon _ (High p wt T) _ hc
  intro i hi
  classical
  by_cases hp : p i
  · exact Or.inl hp
  · right
    exact Nat.lt_of_not_ge (fun hw => hi ⟨hp,hw⟩)

theorem positive_hits_cut {I : Type} (C : (I → Prop) → Prop)
    (mono : ∀ s t, Included s t → C s → C t)
    (s D : I → Prop) (pos : C s) (neg : ¬C (fun i => ¬D i)) :
    ∃ i, s i ∧ D i := by
  classical
  apply Classical.byContradiction
  intro h
  apply neg
  apply mono s _ _ pos
  intro i hi hd
  exact h ⟨i,hi,hd⟩

theorem margin (a l m : Nat) (h : a ≥ 4*(m+1))
    (hl : l ≥ a) : 2*(m+1)<l := by omega

#print axioms low_cut_optimal
#print axioms threshold_cover
#print axioms positive_hits_cut
#print axioms margin
end Root1831
