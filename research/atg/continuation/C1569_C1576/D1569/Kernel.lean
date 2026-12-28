import Std
namespace ATG.PaperII.Kernel1569
/-- A partial functional constraint forces the output of every passing
assignment once its input values are known. -/
theorem local_unique {A B : Type} (R : A → B → Prop)
    (functional : ∀ a b c, R a b → R a c → b=c)
    (a : A) (b c : B) (hb : R a b) (hc : R a c) : b=c :=
  functional a b c hb hc

/-- A seed map injective on valid assignments means seed equality forces
assignment equality; no assertion about efficient search. -/
theorem seed_injective {W S : Type} (V : W → Prop) (seed : W → S)
    (determined : ∀ x y, V x → V y → seed x = seed y → x=y)
    (x y : W) (hx : V x) (hy : V y) (he : seed x = seed y) : x=y :=
  determined x y hx hy he

/-- A correct covered YES plus all uncovered branches returning NO yields
genuine witness escape at every Q failure, assuming total actual records. -/
theorem fail_escape {F : Type} (Covered Sat Q : F → Prop)
    (pass : ∀ f, Covered f → Q f) (negative : ∀ f, ¬ Sat f → Q f)
    (f : F) (bad : ¬ Q f) : ¬Covered f ∧ Sat f := by
  constructor
  · intro h; exact bad (pass f h)
  · exact Classical.byContradiction (fun h => bad (negative f h))

theorem total_section {A B : Type} (Base : A → Prop) (Def : A → B → Prop)
    (total : ∀ a, ∃ b,Def a b) :
    (∃ a,Base a) ↔ ∃ a b, Base a ∧ Def a b := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := total a
    exact ⟨a,b,ha,hb⟩
  · rintro ⟨a,b,ha,hb⟩;exact ⟨a,ha⟩
#print axioms fail_escape
#print axioms total_section
end ATG.PaperII.Kernel1569
