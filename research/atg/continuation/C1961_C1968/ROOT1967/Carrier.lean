import Std
namespace Carrier

theorem one_failing_pair {F W Z : Type}
    (RepF : F → Prop) (RepW : W → Prop) (RepZ : Z → Prop)
    (Q : F → W → Z → Prop)
    (total : ∀ f w, RepF f → RepW w → ∃ z, RepZ z ∧ Q f w z)
    (f : F) (w : W) (hf : RepF f) (hw : RepW w)
    (bad : ∀ z, ¬ Q f w z) : False := by
  obtain ⟨z, _, hz⟩ := total f w hf hw
  exact bad z hz

theorem forbidden_carrier {A F W Z : Type}
    (In : A → Prop) (RepF : F → Prop) (RepW : W → Prop) (RepZ : Z → Prop)
    (len : A → Nat) (N : Nat) (Q : F → W → Z → Prop)
    (ext : A → F × W)
    (closed : ∀ a, In a → RepF (ext a).1 ∧ RepW (ext a).2)
    (success : ∀ a, N ≤ len a → ∀ z, ¬ Q (ext a).1 (ext a).2 z)
    (total : ∀ f w, RepF f → RepW w → ∃ z, RepZ z ∧ Q f w z) :
    ∀ a, In a → len a < N := by
  intro a ha
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨hf,hw⟩ := closed a ha
  exact one_failing_pair RepF RepW RepZ Q total (ext a).1 (ext a).2 hf hw (success a h)

theorem record_below {Z A : Type}
    (In : A → Prop) (RepZ : Z → Prop) (serialize : Z → A)
    (sz : Z → Nat) (len : A → Nat) (N : Nat)
    (repr : ∀ z, RepZ z → In (serialize z))
    (length_eq : ∀ z, len (serialize z) = sz z)
    (ceiling : ∀ a, In a → len a < N) :
    ∀ z, RepZ z → sz z < N := by
  intro z hz
  have h := ceiling (serialize z) (repr z hz)
  rw [length_eq] at h
  exact h

theorem verified_candidate {E X Y : Type}
    (good : E → Prop) (domain : Y → Prop)
    (f : X → Y) (run : E → Y → X) (codes : List E)
    (complete : ∀ e, good e → ∀ y, domain y → f (run e y) = y)
    (present : ∃ e, e ∈ codes ∧ good e) :
    ∀ y, domain y → ∃ e ∈ codes, f (run e y) = y := by
  intro y hy
  obtain ⟨e,he,hg⟩ := present
  exact ⟨e,he,complete e hg y hy⟩

#print axioms one_failing_pair
#print axioms forbidden_carrier
#print axioms record_below
#print axioms verified_candidate
end Carrier
