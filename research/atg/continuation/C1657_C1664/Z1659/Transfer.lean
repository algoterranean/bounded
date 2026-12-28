import Std
namespace CycleZ1659
theorem tagged_specialization {X I : Type} (H : I → X → Bool)
    (psi : I → X → Bool) (C : I → X → Bool)
    (hTag : ∀ i x, H i x = psi i x)
    (hC : ∀ i x, C i x = H i x) :
    ∀ i x, C i x = psi i x := fun i x => (hC i x).trans (hTag i x)
theorem combo_transfer {X I : Type} (B : (I → Bool) → Bool)
    (psi C : I → X → Bool) (phi : X → Bool)
    (h : ∀ x, phi x=B (fun i => psi i x))
    (hc : ∀ i x, C i x=psi i x) :
    ∀ x, phi x=B (fun i => C i x) := by
  intro x
  rw [h x]
  congr
  funext i
  exact (hc i x).symm
theorem adaptive_existential {A : Type} (R : A → A → Prop) (a : A)
    (h : ∀ x y, R a x ∨ R x y) : ∃ e, ∀ y, R e y := by
  classical
  by_cases ha : ∀ x, R a x
  · exact ⟨a,ha⟩
  · have hx : ∃ x, ¬ R a x := Classical.not_forall.mp ha
    obtain ⟨x,hx⟩ := hx
    exact ⟨x,fun y => (h x y).resolve_left hx⟩
theorem fixed_combine_bound (m n q : Nat) (hn : m ≤ n)
    (hq : q ≤ n) : m*q ≤ n*n := Nat.mul_le_mul hn hq
theorem nonproof_independent (truth : Prop) (prov negprov : Prop)
    (htrue : truth) (soundneg : negprov → ¬truth) (obstruction : ¬prov) :
    ¬prov ∧ ¬negprov := ⟨obstruction,fun h => soundneg h htrue⟩
#print axioms tagged_specialization
#print axioms combo_transfer
#print axioms adaptive_existential
#print axioms fixed_combine_bound
#print axioms nonproof_independent
end CycleZ1659
