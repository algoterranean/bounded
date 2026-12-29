import Std
namespace Z1971
/-- Exact period compression is equality of actual relation membership,
    not an approximation or a representative-only test. -/
theorem quotient_exact {I J : Type} (D : I → Prop) (q : I → J)
    (period : ∀ a b, q a = q b → (D a ↔ D b)) (a : I) :
    (∃ b, D b ∧ q b = q a) ↔ D a := by
  constructor
  · rintro ⟨b,hb,hq⟩
    exact (period b a hq).mp hb
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem merged_projection {U I J : Type} (OK : U → Prop) (r : U → I)
    (q : I → J) (u : U) (h : OK u) :
    ∃ z, OK z ∧ q (r z) = q (r u) := ⟨u,h,rfl⟩

theorem merged_lift {U I J : Type} (OK : U → Prop) (r : U → I)
    (q : I → J) (period : ∀ a b, q a = q b →
      ((∃ u, OK u ∧ r u = a) ↔ ∃ u, OK u ∧ r u = b))
    (a : I) (h : ∃ u, OK u ∧ q (r u) = q a) :
    ∃ u, OK u ∧ r u = a := by
  obtain ⟨u,hu,hq⟩ := h
  exact (period (r u) a hq).mp ⟨u,hu,rfl⟩

theorem outside_overlap {A : Type} (U O I J : A → Prop)
    (cut : ∀ x, I x ↔ U x ∧ O x) (sub : ∀ x, J x → I x)
    (x : A) : (U x ∧ (O x ∨ J x)) ↔ I x := by
  constructor
  · rintro ⟨hu,ho | hj⟩
    · exact (cut x).mpr ⟨hu,ho⟩
    · exact sub x hj
  · intro hi
    exact ⟨((cut x).mp hi).1,Or.inl ((cut x).mp hi).2⟩

theorem rank_telescope (a b c p q : Nat) (h₁ : a = b+p)
    (h₂ : b = c+q) : a = c+(p+q) := by
  rw [h₁,h₂,Nat.add_assoc,Nat.add_comm q p]

theorem composed_lift {A B C : Type} (P : A → Prop) (Q : B → Prop)
    (R : C → Prop) (f : B → A) (g : C → B)
    (hf : ∀ b, Q b → P (f b)) (hg : ∀ c, R c → Q (g c))
    (c : C) (hc : R c) : P (f (g c)) := hf _ (hg _ hc)

#print axioms quotient_exact
#print axioms merged_projection
#print axioms merged_lift
#print axioms outside_overlap
#print axioms rank_telescope
#print axioms composed_lift
end Z1971
