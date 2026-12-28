import Std

theorem nonface_support_no {W S A : Type}
    (valid : W → Prop) (accept : S → Prop) (face : S → Prop)
    (anchorValid : A → Prop)
    (project : ∀ w, valid w → ∃ s, accept s)
    (allForbidden : ∀ s, accept s → ¬ face s)
    (lift : ∀ w s, valid w → accept s → ¬ face s → ∃ a, anchorValid a)
    (protect : ¬ ∃ a, anchorValid a) :
    ¬ ∃ w, valid w := by
  intro ⟨w,hw⟩
  obtain ⟨s,hs⟩ := project w hw
  exact protect (lift w s hw hs (allForbidden s hs))

theorem accepted_face_yes {S W : Type} (accept face : S → Prop)
    (valid : W → Prop) (choose : ∃ s, accept s ∧ face s)
    (lift : ∀ s, accept s → face s → ∃ w, valid w) :
    ∃ w, valid w := by
  obtain ⟨s,ha,hf⟩ := choose
  exact lift s ha hf

theorem disclosure_step (old new steps k total : Nat)
    (hOld : old ≤ steps*k) (hNew : new ≤ old+k) (hCap : (steps+1)*k < total) :
    new < total := by
  have h : new ≤ (steps+1)*k := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans hNew (Nat.add_le_add_right hOld k)
  exact Nat.lt_of_le_of_lt h hCap

theorem face_fuel_compatible {P W R : Type}
    (isProtected : P → Prop) (contains : P → W → Prop)
    (record : P → R → Prop) (p : P) (w : W) (z : R)
    (hp : isProtected p) (hw : contains p w) (hz : record p z) :
    ∃ t, isProtected t ∧ contains t w ∧ record t z :=
  ⟨p,hp,hw,hz⟩

#print axioms nonface_support_no
#print axioms accepted_face_yes
#print axioms disclosure_step
#print axioms face_fuel_compatible
