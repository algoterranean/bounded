import Std
namespace ATG.PaperII.Recovery1633
/-- A hypothetical witness either routes to a protected omitted target
or exposes one of the represented concrete candidates. -/
theorem compatible_covered {W B I : Type} (Val : W → Prop) (Target : B → Prop)
    (cand : I → W)
    (cover : ∀ w, Val w → (∃ b,Target b) ∨ (∃ i, Val (cand i)))
    (omitted : ¬∃ b,Target b) (actual : ∃ w,Val w) :
    ∃ i,Val (cand i) := by
  obtain ⟨w,hw⟩ := actual
  rcases cover w hw with h|h
  · exact False.elim (omitted h)
  · exact h

/-- Actual absence of every roster witness turns the same funnel into
a relative witness transport. -/
theorem roster_empty_route {W B I : Type} (Val : W → Prop) (Target : B → Prop)
    (cand : I → W)
    (cover : ∀ w, Val w → (∃ b,Target b) ∨ (∃ i, Val (cand i)))
    (absent : ∀ i, ¬ Val (cand i)) :
    ∀ w,Val w → ∃ b,Target b := by
  intro w hw
  rcases cover w hw with h|h
  · exact h
  · obtain ⟨i,hi⟩ := h
    exact False.elim (absent i hi)

/-- Joint winning proof and local failure funnel imply the global cover. -/
theorem joint_cover {W B I J : Type} (Val : W → Prop) (Target : B → Prop)
    (cand : I → W) (Fail : W → J → Prop)
    (joint : ∀ w, Val w → ∃ j,Fail w j)
    (localRoute : ∀ w j, Val w → Fail w j → (∃ b,Target b) ∨ (∃ i,Val (cand i))) :
    ∀ w,Val w → (∃ b,Target b) ∨ (∃ i,Val (cand i)) := by
  intro w hw
  obtain ⟨j,hj⟩ := joint w hw
  exact localRoute w j hw hj

theorem no_both {W B I : Type} (Val : W → Prop) (Target : B → Prop)
    (cand : I → W) (cover : ∀ w, Val w → (∃ b,Target b) ∨ (∃ i, Val (cand i)))
    (omitted : ¬∃ b,Target b) (absent : ∀ i, ¬Val (cand i)) :
    ¬∃ w,Val w := by
  rintro ⟨w,hw⟩
  exact omitted (roster_empty_route Val Target cand cover absent w hw)
#print axioms compatible_covered
#print axioms roster_empty_route
#print axioms joint_cover
end ATG.PaperII.Recovery1633
