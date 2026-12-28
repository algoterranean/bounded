import Std
namespace ROOT1703

-- The following are the abstract logical consequences after an embedding
-- with the stated universal-diagram preservation is constructed.
theorem existential_equiv {M N : Type} (i : M → N)
    (PM : M → M → Prop) (PN : N → N → Prop)
    (openPres : ∀ a b, PM a b → PN (i a) (i b))
    (universalPres : ∀ a, (∀ b, ¬ PM a b) → ∀ c, ¬ PN (i a) c)
    (a : M) : (∃ b, PM a b) ↔ ∃ c, PN (i a) c := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨i b,openPres a b hb⟩
  · rintro ⟨c,hc⟩
    apply Classical.byContradiction
    intro h
    have hn : ∀ b, ¬ PM a b := fun b hb => h ⟨b,hb⟩
    exact universalPres a hn c hc

theorem forall_exists_reflect {M N : Type} (i : M → N)
    (PM : M → M → Prop) (PN : N → N → Prop)
    (reflect : ∀ a, (∃ b, PN (i a) b) → ∃ b, PM a b)
    (newTotal : ∀ a, ∃ b, PN a b) : ∀ a, ∃ b, PM a b :=
  fun a => reflect a (newTotal (i a))

theorem all_old_omissions_preserve {M N : Type} (i : M → N)
    (R : Nat → M → M → Prop) (S : Nat → N → N → Prop)
    (reflect : ∀ r a, (∃ b, S r (i a) b) → ∃ b, R r a b)
    (absence : ∀ r a b, ¬ R r a b) :
    ∀ r a b, ¬ S r (i a) b := by
  intro r a b hs
  obtain ⟨c,hc⟩ := reflect r a ⟨b,hs⟩
  exact absence r a c hc

theorem verifier_must_change {F E C : Type}
    (oldKey : F) (oldCode newCode : E) (oldCert : C)
    (oldDegree newDegree : Nat)
    (bound : F → C → Nat → Prop)
    (monotone : ∀ f c d d', d ≤ d' → bound f c d → bound f c d')
    (accept : E → F → C → Prop)
    (positive : F → Prop)
    (newSound : ∀ f c, accept newCode f c → bound f c newDegree → ¬ positive f)
    (oldAccept : accept oldCode oldKey oldCert)
    (oldBound : bound oldKey oldCert oldDegree)
    (larger : oldDegree ≤ newDegree)
    (newPositive : positive oldKey) : newCode ≠ oldCode := by
  intro same
  subst newCode
  exact newSound oldKey oldCert oldAccept
    (monotone oldKey oldCert oldDegree newDegree larger oldBound) newPositive

#print axioms existential_equiv
#print axioms forall_exists_reflect
#print axioms all_old_omissions_preserve
#print axioms verifier_must_change
end ROOT1703
