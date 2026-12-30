import Std
namespace Root2087
-- Twice signed correlation in a finite population: 2a-p.
theorem np_correlation_upper (n p a o err : Int)
 (h₁ : 2*(2*a+n-o-p) ≤ n+2*err)
 (bias : n-2*o ≥ -2*err) :
 2*a-p ≤ 2*err := by omega
theorem np_correlation_lower (n p a o err : Int)
 (h₂ : 2*(2*a+n-o-p) ≥ n-2*err)
 (bias : n-2*o ≤ 2*err) :
 2*a-p ≥ -2*err := by omega
theorem difference_discrepancy (x y z bound : Int)
 (hx : -bound≤x ∧ x≤bound) (hy : -bound≤y ∧ y≤bound)
 (hz : z=x-y) : -2*bound≤z ∧ z≤2*bound := by omega
theorem fixed_mask_correct (ep en dp dn err : Int)
 (hp : -2*err≤dp ∧ dp≤2*err)
 (hn : -2*err≤dn ∧ dn≤2*err) :
 ep+en+dn-dp ≤ ep+en+4*err := by omega
theorem masked_three_round (r p₁ p₂ obstruction e₁ e₂ e₃ : Nat)
 (h₁ : r≤2*p₁+2*e₁) (h₂ : p₁≤2*p₂+2*e₂)
 (h₃ : p₂≤obstruction+4*e₃) :
 r≤4*obstruction+2*e₁+4*e₂+16*e₃ := by omega
theorem signed_cell_indicator (a b : Bool) :
 (if a && !b then (1:Int) else 0) =
 (if a then 1 else 0) - (if a && b then 1 else 0) := by cases a <;> cases b <;> decide
inductive Paired {I W : Type} (V : I → W → Prop) : List I → List W → Prop
 | nil : Paired V [] []
 | cons {i w xs ws} : V i w → Paired V xs ws → Paired V (i::xs) (w::ws)
theorem sat_conjunction {I W : Type} (V : I → W → Prop)
 (xs : List I) (h : ∀ i, i∈xs → ∃ w, V i w) :
 ∃ (ws : List W), Paired V xs ws := by
 induction xs with
 | nil => exact ⟨[], .nil⟩
 | cons a xs ih =>
   obtain ⟨w,hw⟩ := h a (by simp)
   obtain ⟨ws,hws⟩ := ih (fun i hi => h i (by simp [hi]))
   exact ⟨w::ws, .cons hw hws⟩
#print axioms np_correlation_upper
#print axioms np_correlation_lower
#print axioms difference_discrepancy
#print axioms fixed_mask_correct
#print axioms masked_three_round
#print axioms signed_cell_indicator
#print axioms sat_conjunction
end Root2087
