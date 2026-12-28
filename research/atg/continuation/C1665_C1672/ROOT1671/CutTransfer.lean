import Std
namespace ROOT1671

-- Combining finitely many sound proof-verifier branches preserves soundness.
theorem tagged_sound {F Proof : Type} (Unsat : F → Prop)
    (check : Nat → F → Proof → Prop)
    (sound : ∀ i f p, check i f p → Unsat f)
    (f : F) (h : ∃ i p, i < 100 ∧ check i f p) : Unsat f := by
  obtain ⟨i,p,_,hp⟩ := h
  exact sound i f p hp

-- At each standard exponent and checker index, a common later cutoff excludes
-- every candidate in that band. This is the elementary diagonal tail step.
theorem tail_exclusion {P : Type} (size : P → Nat)
    (check : Nat → P → Prop) (bound : Nat → Nat)
    (mono : ∀ a b, a ≤ b → bound a ≤ bound b)
    (i j k : Nat) (hji : j ≤ i) (hki : k ≤ i)
    (no : ∀ j, j ≤ i → ∀ p, size p ≤ bound i → ¬ check j p)
    (p : P) (hp : size p ≤ bound k) : ¬ check j p :=
  no j hji p (Nat.le_trans hp (mono k i hki))

-- A number-initial cut contains every bounded-quantifier witness beneath a
-- represented endpoint; this is exactly the existential induction step.
theorem bounded_exists {N : Type} (le : N → N → Prop) (I : N → Prop)
    (initial : ∀ {x b}, le x b → I b → I x)
    (b : N) (hb : I b) (A : N → Prop) :
    (∃ x, I x ∧ le x b ∧ A x) ↔ (∃ x, le x b ∧ A x) := by
  constructor
  · rintro ⟨x,_,hx,ha⟩
    exact ⟨x,hx,ha⟩
  · rintro ⟨x,hx,ha⟩
    exact ⟨x,initial hx hb,hx,ha⟩

theorem bounded_forall {N : Type} (le : N → N → Prop) (I : N → Prop)
    (initial : ∀ {x b}, le x b → I b → I x)
    (b : N) (hb : I b) (A : N → Prop) :
    (∀ x, I x → le x b → A x) ↔ (∀ x, le x b → A x) := by
  constructor
  · intro h x hx
    exact h x (initial hx hb) hx
  · intro h x _ hx
    exact h x hx

theorem no_banked_completeness_at_anchor {Inst W P : Type}
    (Bank : Inst → Prop) (Val : Inst → W → Prop)
    (Check : Nat → Inst → P → Prop) (a : Inst)
    (B : Bank a) (neg : ∀ w, ¬ Val a w)
    (noproof : ∀ j p, ¬ Check j a p) (j : Nat) :
    ¬ (∀ x, ∃ w p, ¬ Bank x ∨ Val x w ∨ Check j x p) := by
  intro h
  obtain ⟨w,p,hp⟩ := h a
  rcases hp with hB | hW | hP
  · exact hB B
  · exact neg w hW
  · exact noproof j p hP

#print axioms tagged_sound
#print axioms tail_exclusion
#print axioms bounded_exists
#print axioms bounded_forall
#print axioms no_banked_completeness_at_anchor
end ROOT1671
