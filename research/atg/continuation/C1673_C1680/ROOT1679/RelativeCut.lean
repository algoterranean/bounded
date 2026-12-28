import Std
namespace ROOT1679

-- Abstract finite maximum step: if every input's true elapsed is represented
-- and a maximum is attained, its bound is represented too.
theorem attained_cap {Input Cost : Type} (cost : Input → Cost)
    (inWindow : Input → Prop) (represented : Cost → Prop)
    (h : ∀ f, inWindow f → represented (cost f))
    (fmax : Input) (hf : inWindow fmax) :
    represented (cost fmax) := h fmax hf

-- A decision circuit for all prefix questions can be used to select a genuine
-- witness; the following local invariant is the exact one-bit choice step.
theorem prefix_step {W : Type} (L R : W → Prop)
    (h : ∃ w, L w ∨ R w) : (∃ w, L w) ∨ (∃ w, R w) := by
  obtain ⟨w,hw⟩ := h
  rcases hw with hl | hr
  · exact Or.inl ⟨w,hl⟩
  · exact Or.inr ⟨w,hr⟩

-- The usual negligible-success condition fails if success=1 infinitely often.
-- Rational probabilities not needed for this logical tail exclusion.
theorem not_eventually_failure (success : Nat → Prop)
    (often : ∀ N, ∃ n, n ≥ N ∧ success n) :
    ¬ ∃ N, ∀ n, n ≥ N → ¬ success n := by
  rintro ⟨N, h⟩
  obtain ⟨n,hn,hs⟩ := often N
  exact h n hn hs

-- Shared countermodel refutes the proposed implication while standard
-- truth supplies the other polarity; no internal proof-theory claim here.
theorem common_countermodel {M : Type} (T D C : M → Prop)
    (m : M) (hm : T m) (hd : ¬ D m) (hc : ¬ C m) :
    ¬ (∀ x, T x → ¬ D x → C x) := by
  intro h
  exact hc (h m hm hd)

theorem relative_both_polarities {M : Type} (T side C : M → Prop)
    (good bad : M) (tg : T good) (tb : T bad)
    (sg : side good) (sb : side bad) (cg : C good) (cb : ¬ C bad) :
    ¬ (∀ m, T m → side m → C m) ∧ ¬ (∀ m, T m → side m → ¬ C m) := by
  constructor
  · intro h
    exact cb (h bad tb sb)
  · intro h
    exact h good tg sg cg
#print axioms attained_cap
#print axioms prefix_step
#print axioms not_eventually_failure
#print axioms common_countermodel
#print axioms relative_both_polarities
end ROOT1679
