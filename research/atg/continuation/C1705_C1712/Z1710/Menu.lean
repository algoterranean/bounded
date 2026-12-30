import Std
namespace Z1710

theorem finite_menu_safe {F V C W : Type} (Accept : V → F → C → Prop)
    (Sat : F → W → Prop) (menu : List V)
    (safe : ∀ v ∈ menu, ∀ f c, Accept v f c → ¬∃ w, Sat f w)
    (f : F) (h : ∃ v ∈ menu, ∃ c, Accept v f c) : ¬∃ w, Sat f w := by
  rcases h with ⟨v,hv,c,hc⟩
  exact safe v hv f c hc

theorem menu_monotone {F V C : Type} (Accept : V → F → C → Prop)
    (small large : List V) (incl : ∀ v ∈ small, v ∈ large)
    (f : F) (h : ∃ v ∈ small, ∃ c, Accept v f c) :
    ∃ v ∈ large, ∃ c, Accept v f c := by
  rcases h with ⟨v,hv,c,hc⟩
  exact ⟨v,incl v hv,c,hc⟩

/-- Old negative status stays negative by reflection of existential witnesses. -/
theorem reflect_negative {F W₀ W₁ : Type}
    (S₀ : F → W₀ → Prop) (S₁ : F → W₁ → Prop)
    (reflect : ∀ f, (∃ w, S₁ f w) → ∃ w, S₀ f w)
    (f : F) (negative : ¬∃ w, S₀ f w) : ¬∃ w, S₁ f w := by
  intro h
  exact negative (reflect f h)

/-- If induction fails in the union with an old counterexample,
    reflecting the predicate to an induction model transfers failure. -/
theorem pind_failure_transfer {A B : Type}
    (embed : A → B) (halfA : A → A) (halfB : B → B)
    (zA : A) (zB : B) (P : A → Prop) (Q : B → Prop)
    (zero : embed zA = zB)
    (halves : ∀ x, embed (halfA x) = halfB (embed x))
    (equiv : ∀ x, P x ↔ Q (embed x))
    (base : Q zB) (step : ∀ y, Q (halfB y) → Q y)
    (a : A) (failure : ¬Q (embed a))
    (pind : P zA → (∀ x, P (halfA x) → P x) → ∀ x, P x) : False := by
  have hb : P zA := (equiv zA).mpr (by simpa only [zero] using base)
  have hs : ∀ x, P (halfA x) → P x := by
    intro x h
    apply (equiv x).mpr
    apply step
    have hq := (equiv (halfA x)).mp h
    simpa only [halves] using hq
  exact failure ((equiv a).mp (pind hb hs a))

/-- A larger missed menu witnesses every earlier finite omission. -/
theorem finite_submenu_gap {F : Type} (Cov : Nat → F → Prop)
    (mono : ∀ i j f, i ≤ j → Cov i f → Cov j f)
    (neg : F → Prop)
    (miss : ∀ n, ∃ f, neg f ∧ ¬Cov n f)
    (n : Nat) : ∃ f, neg f ∧ ∀ i ≤ n, ¬Cov i f := by
  rcases miss n with ⟨f,hn,hm⟩
  refine ⟨f,hn,?_⟩
  intro i hi hc
  exact hm (mono i n f hi hc)

#print axioms finite_menu_safe
#print axioms menu_monotone
#print axioms reflect_negative
#print axioms pind_failure_transfer
#print axioms finite_submenu_gap
end Z1710
