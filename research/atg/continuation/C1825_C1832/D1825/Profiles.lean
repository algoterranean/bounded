import Std
def MaskSub {I : Type} (a b : I → Prop) : Prop := ∀ i, a i → b i
def Remove {I : Type} (s : I → Prop) (j : I) : I → Prop :=
  fun i => s i ∧ i ≠ j

theorem failed_remove_persists {I : Type} (C : (I → Prop) → Prop)
    (mono : ∀ a b, MaskSub a b → C a → C b)
    (a b : I → Prop) (j : I) (sub : MaskSub b a)
    (failed : ¬C (Remove a j)) : ¬C (Remove b j) := by
  intro h
  apply failed
  exact mono _ _ (fun i hi => ⟨sub i hi.1,hi.2⟩) h

theorem minimal_greedy {I : Type} (C : (I → Prop) → Prop)
    (mono : ∀ a b, MaskSub a b → C a → C b)
    (s u : I → Prop)
    (hfail : ∀ j, s j → ¬C (Remove s j))
    (hsub : MaskSub u s) (hu : C u) :
    ∀ j, s j → u j := by
  intro j hj
  classical
  by_cases h : u j
  · exact h
  · exfalso
    apply hfail j hj
    apply mono u (Remove s j) _ hu
    intro i hi
    refine ⟨hsub i hi,?_⟩
    intro he
    exact h (he ▸ hi)

theorem exact_profile {K W : Type} (canonical : K → W)
    (x y : K) (eq : x=y) : canonical x = canonical y := congrArg canonical eq

#print axioms failed_remove_persists
#print axioms minimal_greedy
#print axioms exact_profile
