import Std
namespace L1662

theorem ax1 (A B : Prop) : A → B → A := fun a _ => a

theorem ax2 (A B C : Prop) :
    (A → B → C) → (A → B) → A → C := fun f g a => f a (g a)

theorem ax3 (A B : Prop) : ((¬ A) → (¬ B)) → B → A := by
  classical
  intro h b
  by_cases a : A
  · exact a
  · exact False.elim (h a b)

theorem alias_both (A t : Prop) (h : t = A) : (t → A) ∧ (A → t) := by
  subst t
  exact ⟨id,id⟩

theorem mp_unit (a b g : Bool) (h : g = (!(a && !b)))
    (ha : a = true) (hg : g = true) : b = true := by
  cases b <;> simp_all

theorem pure_inference_cut (gatesBefore gatesAfter crossedBefore crossedAfter : Nat)
    (hg : gatesAfter = gatesBefore) (hc : crossedAfter = crossedBefore) :
    gatesAfter + crossedAfter = gatesBefore + crossedBefore := by
  simp [hg,hc]

#print axioms ax1
#print axioms ax2
#print axioms ax3
#print axioms alias_both
#print axioms mp_unit
#print axioms pure_inference_cut
end L1662
