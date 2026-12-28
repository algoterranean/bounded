import Init
namespace R1675

-- Soundness of an actual refutation witness excludes full passing paths with
-- the independent affirmative assignment.
theorem twoRoundWins {Witness Proof Record : Type}
    (val : Witness → Prop) (ref : Proof → Prop) (record : Record → Prop)
    (sound : ∀ p, ref p → ∀ w, ¬ val w) :
    ¬ ∃ w p z₁ z₂, val w ∧ ref p ∧ record z₁ ∧ record z₂ := by
  intro h
  obtain ⟨w,p,_,_,hw,hp,_,_⟩ := h
  exact sound p hp w hw

-- Reflection extraction and canonical upper bound characterize positive
-- inputs by existence of checked short refutations of the reflection formula.
-- These two inputs are external PAP hypotheses, not proved by this lemma.
theorem shortReflectionIff {Witness Proof : Type}
    (val : Witness → Prop) (short : Proof → Prop)
    (extract : Proof → Witness) (construct : Witness → Proof)
    (he : ∀ p, short p → val (extract p))
    (hc : ∀ w, val w → short (construct w)) :
    (∃ p, short p) ↔ ∃ w, val w :=
  ⟨fun ⟨p,hp⟩ => ⟨extract p, he p hp⟩,
   fun ⟨w,hw⟩ => ⟨construct w, hc w hw⟩⟩

-- A provider promised only on genuine terminal failures still decides SAT:
-- no need to recognize beforehand whether first YES can actually pass.
theorem terminalProviderDecision {Input Witness Proof : Type}
    (val : Input → Witness → Prop) (short : Input → Proof → Prop)
    (gen : Input → Proof) (extract : Input → Proof → Witness)
    (correct : ∀ x p, short x p → val x (extract x p))
    (complete : ∀ x, (∃ w, val x w) → short x (gen x))
    (x : Input) :
    (∃ w, val x w) ↔ val x (extract x (gen x)) :=
  ⟨fun h => correct x (gen x) (complete x h), fun h => ⟨_, h⟩⟩

-- Pointwise witness recovery for a sampled image under a verified projection.
theorem invertOnSuccess {Seed Image Witness Proof : Type} (g : Seed → Image)
    (val : Image → Witness → Prop) (short : Image → Proof → Prop)
    (extract : Image → Proof → Witness)
    (project : Witness → Seed)
    (he : ∀ y p, short y p → val y (extract y p))
    (hp : ∀ y w, val y w → g (project w) = y)
    (x : Seed) (p : Proof) (hs : short (g x) p) :
    g (project (extract (g x) p)) = g x :=
  hp _ _ (he _ _ hs)

end R1675

#print axioms R1675.twoRoundWins
#print axioms R1675.shortReflectionIff
#print axioms R1675.terminalProviderDecision
#print axioms R1675.invertOnSuccess
