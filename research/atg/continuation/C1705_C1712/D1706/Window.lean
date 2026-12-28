import Std
namespace ATG.Fixed1706
/-- If old hard windows cover every code, no correct verifier exists. -/
theorem cofinal_window_barrier {E I : Type} (Correct : E → Prop)
    (Covered Wrong : E → I → Prop)
    (cofinal : ∀ e, ∃ i,Covered e i)
    (oldUniversal : ∀ e i,Covered e i → Wrong e i)
    (soundWrong : ∀ e i,Wrong e i → ¬Correct e) :
    ¬∃ e,Correct e := by
  rintro ⟨e,he⟩
  obtain ⟨i,hi⟩ := cofinal e
  exact soundWrong e i (oldUniversal e i hi) he
/-- Exhaustive choice checking excludes every actual accepting record
whose choice code is represented in the checked enumeration. -/
theorem exhaustive_negative {R B : Type} (Accept : R → Prop)
    (decode : R → B) (Enumerated : B → Prop) (Pass : B → Prop)
    (coverage : ∀ r,Accept r → Enumerated (decode r))
    (correct : ∀ r,Accept r → Pass (decode r))
    (nonePass : ∀ b,Enumerated b → ¬Pass b) :
    ¬∃ r,Accept r := by
  rintro ⟨r,hr⟩
  exact nonePass (decode r) (coverage r hr) (correct r hr)
/-- Table labels plus actual acceptance witness detect either polarity. -/
theorem wrong_polarity {F : Type} (Sat Accept : F → Prop) (f : F)
    (wrong : (Sat f ∧ Accept f) ∨ (¬Sat f ∧ ¬Accept f)) :
    ¬(∀ x,Accept x ↔ ¬Sat x) := by
  intro h
  rcases wrong with hp|hn
  · exact (h f).mp hp.2 hp.1
  · exact hn.2 ((h f).mpr hn.1)
#print axioms cofinal_window_barrier
#print axioms exhaustive_negative
#print axioms wrong_polarity
end ATG.Fixed1706
