import Std
namespace L2078

theorem noNegative {F Z L : Type} (Legal : F → Prop)
    (No Yes : F → Z → Prop) (Val : F → Prop)
    (Log : F → Z → L) (Good : L → Prop) (Mem : F → L → Prop)
    (logOK : ∀ f z, Legal f → No f z → Good (Log f z))
    (support : ∀ f z g w, Legal f → No f z → Yes g w → Mem g (Log f z))
    (fresh : ∀ l, Good l → ∃ g, Legal g ∧ Val g ∧ ¬ Mem g l)
    (search : ∀ g, Legal g → Val g → ∃ w, Yes g w)
    (f : F) (z : Z) (hl : Legal f) : ¬ No f z := by
  intro hn
  obtain ⟨g,hg,hv,hm⟩ := fresh (Log f z) (logOK f z hl hn)
  obtain ⟨w,hw⟩ := search g hg hv
  exact hm (support f z g w hl hn hw)

theorem terminalDomain {F Z : Type} (Legal Val : F → Prop)
    (No Yes : F → Z → Prop)
    (noN : ∀ f z, Legal f → ¬ No f z)
    (yesSound : ∀ f z, Legal f → Yes f z → Val f)
    (search : ∀ f, Legal f → Val f → ∃ z, Yes f z)
    (f : F) (hl : Legal f) : (∃ z, No f z ∨ Yes f z) ↔ Val f := by
  constructor
  · rintro ⟨z,hn|hy⟩
    · exact False.elim (noN f z hl hn)
    · exact yesSound f z hl hy
  · intro hv
    obtain ⟨z,hz⟩ := search f hl hv
    exact ⟨z,Or.inr hz⟩

theorem noNegativeOnGiven {Z : Type} (No Yes : Z → Prop)
    (hN : ∀ z, ¬ No z) (hY : ∀ z, ¬ Yes z) : ¬ ∃ z, No z ∨ Yes z := by
  rintro ⟨z,hn|hy⟩
  · exact hN z hn
  · exact hY z hy

theorem liveBelowBound (elapsed bound : Nat) (terminal live : Prop)
    (noTerm : ¬ terminal) (shape : terminal ∨ live)
    (safe : live → elapsed < bound) : elapsed < bound := by
  rcases shape with h|h
  · exact False.elim (noTerm h)
  · exact safe h

theorem supportFresh {A L : Type} (support : A → L → Prop)
    (valid : A → Prop) (complete : A → Prop)
    (l : L) (a : A) (ha : valid a) (hm : ¬ support a l)
    (hc : valid a → complete a) (hs : complete a → support a l) : False :=
  hm (hs (hc ha))

#print axioms noNegative
#print axioms terminalDomain
#print axioms noNegativeOnGiven
#print axioms liveBelowBound
#print axioms supportFresh
end L2078
