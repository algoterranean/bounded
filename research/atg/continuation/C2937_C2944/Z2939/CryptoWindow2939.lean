import PaperII
namespace ATG.C2939
open ATG.PaperII ATG.PaperII.Selector

/-- A planted witness to an actual raw formula and a failing search
candidate are an exact positive counterexample, not a coNP certificate.
The caller supplies the compiler's concrete plant and projection laws. -/
theorem raw_error_of_failed_inversion {X Y : Type}
    (f : X → Y) (query : Y → Word) (plant : X → Word)
    (candidate : Word → Word) (project : Word → X)
    (plant_ok : ∀ x, RawParser.verify (query (f x)) (plant x) = true)
    (project_ok : ∀ y a, RawParser.verify (query y) a = true → f (project a) = y)
    (x : X) (bad : f (project (candidate (query (f x)))) ≠ f x) :
    RawParser.verify (query (f x)) (plant x) = true ∧
      RawParser.verify (query (f x)) (candidate (query (f x))) = false := by
  refine ⟨plant_ok x,?_⟩
  cases h : RawParser.verify (query (f x)) (candidate (query (f x))) with
  | false => rfl
  | true => exact False.elim (bad (project_ok _ _ h))

/-- Mathematically bounded stage certificates plus a uniform genuine
counterexample exclude the SAME internal degree, not only each numeral. -/
theorem internal_degree_refutation {N C F W : Type}
    (pos : N → Prop) (cap : N → N → C → Prop)
    (allowed : N → F → W → Prop) (good : F → W → Prop)
    (search : C → F → W) (stage : N → N)
    (hard : ∀ d, pos d → ∀ c, cap d (stage d) c →
      ∃ f w, allowed (stage d) f w ∧ good f w ∧ ¬ good f (search c f)) :
    ¬ ∃ d, pos d ∧ ∀ n, ∃ c, cap d n c ∧
      ∀ f w, allowed n f w → good f w → good f (search c f) := by
  intro ⟨d,hd,h⟩
  obtain ⟨c,hcap,hsearch⟩ := h (stage d)
  obtain ⟨f,w,ha,hw,hbad⟩ := hard d hd c hcap
  exact hbad (hsearch f w ha hw)

/-- No candidate can falsely report a verified inversion, even when
all but one portfolio members give arbitrary erroneous answers. -/
theorem checked_portfolio {X Y : Type} (f : X → Y)
    (ok : X → Bool) (y : Y) (correct : ∀ x, ok x = true ↔ f x = y)
    (cs : List X) (one : ∃ x ∈ cs, f x = y) :
    ∃ x ∈ cs, ok x = true ∧ f x = y := by
  obtain ⟨x,hx,hf⟩ := one
  exact ⟨x,hx,(correct x).mpr hf,hf⟩

#print axioms raw_error_of_failed_inversion
#print axioms internal_degree_refutation
#print axioms checked_portfolio
end ATG.C2939
