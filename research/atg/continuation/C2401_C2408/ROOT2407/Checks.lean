import Std

namespace ATG.C2407

-- These statements keep the mathematical/model interfaces explicit.
theorem exact_provability
    (satInC pEqNP provesD : Prop)
    (standardFalse : ¬ pEqNP → ¬ provesD)
    (omissionFalse : pEqNP → ¬ satInC → ¬ provesD)
    (construct : satInC → provesD) :
    provesD ↔ satInC := by
  constructor
  · intro hp
    by_cases hc : satInC
    · exact hc
    · by_cases he : pEqNP
      · exact False.elim (omissionFalse he hc hp)
      · exact False.elim (standardFalse he hp)
  · exact construct

theorem exact_independence
    (satInC provesD provesNotD : Prop)
    (classification : provesD ↔ satInC)
    (positiveModel : ¬ provesNotD) :
    (¬ provesD ∧ ¬ provesNotD) ↔ ¬ satInC := by
  constructor
  · intro h hs
    exact h.1 (classification.mpr hs)
  · intro h
    exact ⟨fun hp => h (classification.mp hp), positiveModel⟩

theorem bare_inclusion
    (strongD strongNotD weakD weakNotD : Prop)
    (incD : weakD → strongD)
    (incN : weakNotD → strongNotD)
    (ind : ¬ strongD ∧ ¬ strongNotD) :
    ¬ weakD ∧ ¬ weakNotD :=
  ⟨fun h => ind.1 (incD h), fun h => ind.2 (incN h)⟩

theorem equality_world
    (pEqNP strictC satInC provesD provesNotD : Prop)
    (eq : pEqNP)
    (strictIff : pEqNP → (strictC ↔ ¬ satInC))
    (classify : provesD ↔ satInC)
    (standardPositive : pEqNP → ¬ provesNotD) :
    (¬ provesD ∧ ¬ provesNotD) ↔ strictC := by
  rw [strictIff eq]
  exact exact_independence satInC provesD provesNotD classify (standardPositive eq)

-- Predicate abstraction of the universal identities furnishing D.
theorem witness_terms_supply_totality
    {Input Code Record Witness : Type}
    (legalCode : Code → Prop) (goodInput : Input → Prop)
    (valid : Code → Input → Record → Prop)
    (yes : Record → Prop) (val : Input → Witness → Prop)
    (e : Code) (rec : Input → Record) (wit : Input → Witness)
    (legal : legalCode e)
    (records : ∀ f, goodInput f → valid e f (rec f))
    (pos : ∀ f, goodInput f → yes (rec f) → val f (wit f))
    (challenge : ∀ f w, goodInput f → val f w → yes (rec f)) :
    ∃ c, legalCode c ∧ ∀ f, goodInput f →
      ∃ r, valid c f r ∧ (yes r ↔ ∃ w, val f w) := by
  refine ⟨e, legal, ?_⟩
  intro f hf
  refine ⟨rec f, records f hf, ?_, ?_⟩
  · intro hy
    exact ⟨wit f, pos f hf hy⟩
  · rintro ⟨w, hw⟩
    exact challenge f w hf hw

-- A premise already follows in the collapsed world; dropping the
-- strictness condition from an augmented-theory theorem would separate classes.
theorem pcm_only_would_separate
    (collapsed pcm provesD provesNotD : Prop)
    (collapse_pcm : collapsed → pcm)
    (collapse_proof : collapsed → provesD)
    (claimed : pcm → (¬ provesD ∧ ¬ provesNotD)) :
    ¬ collapsed := by
  intro h
  exact (claimed (collapse_pcm h)).1 (collapse_proof h)

theorem old_graph_totality_supplies_decision
    {Input Code Record Witness Support : Type}
    (legal : Code → Prop) (good : Input → Prop)
    (valid : Code → Input → Record → Prop) (yes : Record → Prop)
    (val : Input → Witness → Prop)
    (graph : Input → Record → Witness → Support → Prop)
    (e : Code) (eLegal : legal e)
    (total : ∀ f, good f → ∃ r w z, graph f r w z)
    (rec : ∀ f r w z, good f → graph f r w z → valid e f r)
    (positive : ∀ f r w z, good f → graph f r w z → yes r → val f w)
    (negativeCheck : ∀ f r w z v, good f → graph f r w z → val f v → yes r) :
    ∃ c, legal c ∧ ∀ f, good f →
      ∃ r, valid c f r ∧ (yes r ↔ ∃ w, val f w) := by
  refine ⟨e, eLegal, ?_⟩
  intro f hf
  obtain ⟨r,w,z,hg⟩ := total f hf
  refine ⟨r, rec f r w z hf hg, ?_, ?_⟩
  · intro h
    exact ⟨w, positive f r w z hf hg h⟩
  · rintro ⟨v,hv⟩
    exact negativeCheck f r w z v hf hg hv

#print axioms exact_provability
#print axioms exact_independence
#print axioms bare_inclusion
#print axioms equality_world
#print axioms witness_terms_supply_totality
#print axioms pcm_only_would_separate
#print axioms old_graph_totality_supplies_decision

end ATG.C2407
