import Std
namespace CanonicalCut

/-- Retrieval of any ambient bad witness into H transfers open universal correctness. -/
theorem universal_from_retrieval {W : Type} (H : W → Prop) (C : W → Prop)
    (bad : W → Prop)
    (retrieve : ∀ x, C x → bad x → ∃ y, H y ∧ bad y)
    (goodH : ∀ x, H x → ¬ bad x) : ∀ x, C x → ¬ bad x := by
  intro x hx hb
  obtain ⟨y, hy, hby⟩ := retrieve x hx hb
  exact goodH y hy hby

/-- Actual verified search accepts only if its output is a real witness. -/
theorem verified_search_correct {F W : Type} (Val : F → W → Prop)
    (Search : F → W) (correct : ∀ f w, Val f w → Val f (Search f))
    (f : F) : Val f (Search f) ↔ ∃ w, Val f w := by
  constructor
  · intro hs; exact ⟨Search f, hs⟩
  · intro h; obtain ⟨w, hw⟩ := h; exact correct f w hw

/-- A polynomial-scale safety counterexample is a single tuple of honest witnesses. -/
theorem safety_transfer {F W N : Type} (HC : F → W → N → Prop) (CC : F → W → N → Prop)
    (Val : F → W → Prop) (Accept : F → N → Prop)
    (retrieve : ∀ f w n, CC f w n → Val f w → Accept f n →
      ∃ f' w' n', HC f' w' n' ∧ Val f' w' ∧ Accept f' n')
    (safeH : ∀ f w n, HC f w n → Val f w → ¬ Accept f n) :
    ∀ f w n, CC f w n → Val f w → ¬ Accept f n := by
  intro f w n hc hw hn
  obtain ⟨f', w', n', hh, hval, hacc⟩ := retrieve f w n hc hw hn
  exact safeH f' w' n' hh hval hacc

/-- A higher-level retrieval of a genuinely missing signed answer transfers completeness. -/
theorem completeness_transfer {F W N : Type}
    (H : F → Prop) (C : F → Prop) (VH VC : F → W → Prop) (NH NC : F → N → Prop)
    (retrieve : ∀ f, C f → (∀ w, ¬ VC f w) → (∀ n, ¬ NC f n) →
      ∃ g, H g ∧ (∀ w, ¬ VH g w) ∧ (∀ n, ¬ NH g n))
    (completeH : ∀ f, H f → (∃ w, VH f w) ∨ (∃ n, NH f n)) :
    ∀ f, C f → ¬ ((∀ w, ¬ VC f w) ∧ (∀ n, ¬ NC f n)) := by
  intro f hf h
  obtain ⟨g,hg,hv,hn⟩ := retrieve f hf h.1 h.2
  cases completeH g hg with
  | inl hpos => obtain ⟨w, hw⟩ := hpos; exact hv w hw
  | inr hneg => obtain ⟨n, hnn⟩ := hneg; exact hn n hnn

/-- Under ordinary classical logic, absence of a missing answer is completeness. -/
theorem no_missing_complete {W N : Type} (V : W → Prop) (A : N → Prop)
    (h : ¬ ((∀ w, ¬ V w) ∧ (∀ n, ¬ A n))) : (∃ w, V w) ∨ (∃ n, A n) := by
  classical
  by_cases hv : ∃ w, V w
  · exact Or.inl hv
  · by_cases ha : ∃ n, A n
    · exact Or.inr ha
    · exact False.elim (h ⟨fun w hw => hv ⟨w,hw⟩, fun n hn => ha ⟨n,hn⟩⟩)

#print axioms universal_from_retrieval
#print axioms verified_search_correct
#print axioms safety_transfer
#print axioms completeness_transfer
#print axioms no_missing_complete
end CanonicalCut
