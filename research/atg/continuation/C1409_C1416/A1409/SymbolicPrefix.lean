import Std

-- Abstract source logic. Formal PV syntax/EF translation, native code,
-- and Goedel-II arithmetization are external mathematical dependencies.
theorem symbolic_prefix_negative
    {P F W Z : Type} (pref : P → Prop) (next : P → F)
    (valid : F → W → Prop) (complete : P → Z → Prop)
    (winning : ∀ p, pref p → ∀ z, ¬ complete p z)
    {f : F}
    (symbolic : ∃ p, pref p ∧ next p = f ∧
      ∀ w, valid f w → ∃ z, complete p z) : ∀ w, ¬ valid f w := by
  intro w hw
  obtain ⟨p,hp,_,hcomp⟩ := symbolic
  obtain ⟨z,hz⟩ := hcomp w hw
  exact winning p hp z hz

theorem guarded_suffix_proof
    (first suffix neutral : Prop) [Decidable first]
    (winning : first → ¬ suffix) :
    ¬ first ∨ ¬ (if first then suffix else neutral) := by
  classical
  by_cases h : first
  · right
    simpa [h] using winning h
  · exact Or.inl h

theorem sole_failure_not_deletable
    (firstPass suffixPass : Prop) (hfail : ¬ firstPass) (hsuf : suffixPass) :
    (¬ firstPass ∨ ¬ suffixPass) ∧ ¬ (¬ suffixPass) := by
  exact ⟨Or.inl hfail,fun h => h hsuf⟩

theorem sound_checker_excludes_contradiction
    {C F W : Type} (contradiction : C → Prop)
    (compile : C → C) (accept : F → C → Prop) (valid : F → W → Prop)
    (f : F) (w : W) (hw : valid f w)
    (explosion : ∀ c, contradiction c → accept f (compile c))
    (sound : ∀ f c w, accept f c → ¬ valid f w) : ¬ ∃ c, contradiction c := by
  rintro ⟨c,hc⟩
  exact sound f (compile c) w (explosion c hc) hw

#print axioms symbolic_prefix_negative
#print axioms guarded_suffix_proof
#print axioms sole_failure_not_deletable
#print axioms sound_checker_excludes_contradiction
