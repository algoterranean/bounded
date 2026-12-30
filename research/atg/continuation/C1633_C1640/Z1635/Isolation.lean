import Std
set_option linter.unusedVariables false
namespace CycleZ1635
theorem complete_constant_isolate {A : Type} (P : A)
    (legal : Prop) (fails : Nat → Prop) (hL : legal) (hF : ∀ i, fails i) :
    ∀ x : A, x=P → x=P ∧ legal ∧ ∀ i, fails i :=
  fun x h => ⟨h,hL,hF⟩
theorem actual_trace_instance {R W : Type} (accept : R → Prop)
    (cert : W → Prop) (output : R → Nat → W) (t : W) (i : Nat)
    (hSim : ∀ r, accept r → output r i=t)
    (hReject : ∀ r, accept r → ¬cert (output r i)) :
    (∃ r, accept r) → ¬ cert t := by
  intro h hc
  obtain ⟨r,hr⟩ := h
  exact hReject r hr (by rw [hSim r hr]; exact hc)
theorem negative_route {W X Y : Type} (validF : W → Prop) (validA : X → Prop)
    (refA : Y → Prop) (T : W → X ⊕ Y)
    (route : ∀ w, validF w →
      match T w with | Sum.inl x => validA x | Sum.inr y => refA y)
    (noRef : ∀ y, ¬refA y) (w : W) (hw : validF w) :
    ∃ x, validA x := by
  have h := route w hw
  cases ht : T w with
  | inl x =>
    exact ⟨x,by simpa [ht] using h⟩
  | inr y =>
    exact False.elim (noRef y (by simpa [ht] using h))
theorem quasi_cap_exp (l c : Nat) (h : c≤l) :
    2^(l*c) ≤ 2^(l*l) :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left l h)
theorem isolate_contradicts_access {A : Type} (accept : A → Prop)
    (trace : Prop) (h : trace → ∀ t : A, ¬accept t)
    (actualTrace : trace) (t : A) (ht : accept t) : False :=
  h actualTrace t ht
#print axioms complete_constant_isolate
#print axioms actual_trace_instance
#print axioms negative_route
#print axioms quasi_cap_exp
#print axioms isolate_contradicts_access
end CycleZ1635
