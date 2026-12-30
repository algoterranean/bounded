import Lean
namespace G1618
theorem glue_assignments {V D : Type} (L R : V → Prop)
    (a b : V → D) (agrees : ∀ x, L x → R x → a x = b x) :
    ∃ c : V → D, (∀ x, L x → c x = a x) ∧ (∀ x, R x → c x = b x) := by
  classical
  refine ⟨fun x => if L x then a x else b x, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro x hx
    by_cases h : L x
    · simpa [h] using agrees x h hx
    · simp [h]

theorem separator_support {A B S : Type} (P : A → Prop) (Q : B → Prop)
    (left : A → S) (right : B → S) :
    (∃ a b, P a ∧ Q b ∧ left a = right b) ↔
      (∃ s, (∃ a, P a ∧ left a = s) ∧ (∃ b, Q b ∧ right b = s)) := by
  constructor
  · rintro ⟨a,b,pa,qb,h⟩
    exact ⟨left a,⟨a,pa,rfl⟩,⟨b,qb,h.symm⟩⟩
  · rintro ⟨s,⟨a,pa,la⟩,⟨b,qb,rb⟩⟩
    exact ⟨a,b,pa,qb,la.trans rb.symm⟩

theorem activation_support (act : Bool) (P : Prop) :
    (act = true → P) ↔ act = false ∨ P := by
  cases act <;> simp

theorem boundary_parent {V : Type} (L R O : V → Prop) (x : V) :
    ((L x ∨ R x) ∧ O x) →
      (L x ∧ (R x ∨ O x)) ∨ (R x ∧ (L x ∨ O x)) := by
  rintro ⟨h,o⟩
  rcases h with l | r
  · exact Or.inl ⟨l,Or.inr o⟩
  · exact Or.inr ⟨r,Or.inr o⟩

theorem joint_deficit (a b c d : Nat) (h1 : a ≤ c) (h2 : b ≤ d)
    (eq : a+b=c+d) : a=c ∧ b=d := by omega

#print axioms glue_assignments
#print axioms separator_support
#print axioms activation_support
#print axioms boundary_parent
#print axioms joint_deficit
end G1618
