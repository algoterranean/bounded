import Std
namespace Z1563

theorem soleLabel {I L : Type} (ell : I → L) (le : L → L → Prop)
    (positive : I → Prop) (s : I)
    (hanti : ∀ t, le (ell t) (ell s) → t=s)
    (hord : ∀ t, positive t → le (ell t) (ell s))
    (hex : ∃ t, positive t) :
    positive s ∧ ∀ t, positive t → t=s := by
  obtain ⟨t, ht⟩ := hex
  have hts := hanti t (hord t ht)
  constructor
  · rw [← hts]; exact ht
  · intro u hu; exact hanti u (hord u hu)

theorem negativeCoordinate {W : Type} (fromResidual : W → Prop) (query : Prop)
    (lift : ∀ w, fromResidual w → query) (hneg : ¬query) :
    ¬ ∃ w, fromResidual w := by
  intro h
  obtain ⟨w, hw⟩ := h
  exact hneg (lift w hw)

theorem labelChartForbidden {B : Type} (chart label : B → Prop) (t : B)
    (pass : Prop) (h : chart t → label t → pass) (hp : ¬pass) :
    ¬(chart t ∧ label t) := by
  intro ht
  exact hp (h ht.1 ht.2)

theorem deletionPreserves {I : Type} (positive : I → Prop) (s : I)
    (some : ∃ i, positive i) (notOnly : ¬(positive s ∧ ∀ t, positive t → t=s)) :
    ∃ i, positive i ∧ i≠s := by
  classical
  by_cases h : ∃ i, positive i ∧ i≠s
  · exact h
  · exfalso
    apply notOnly
    obtain ⟨i, hi⟩ := some
    have eqs : ∀ t, positive t → t=s := by
      intro t ht
      by_cases he : t=s
      · exact he
      · exact False.elim (h ⟨t,ht,he⟩)
    exact ⟨(eqs i hi) ▸ hi, eqs⟩

theorem projectedRankBound (a m h b : Nat) (hr : a≤b) (ha : a≤m) :
    m+h-b≤m-a+h := by omega

#print axioms soleLabel
#print axioms negativeCoordinate
#print axioms labelChartForbidden
#print axioms deletionPreserves
#print axioms projectedRankBound
end Z1563
