import Std
namespace Z2035

theorem residual_bit (a b c : Bool) :
    ((c ^^ a) = b) ↔ (a = (c ^^ b)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem annihilator_necessity (a c b : Bool) (hann : a=false)
    (h : (c ^^ a)=b) : c=b := by
  subst a
  cases c <;> exact h

theorem guarded_lift {W A P : Type} (Val : W → Prop) (Guard : W → Prop)
    (Act : P → W → W) (satPres : ∀ p w, Val w → Val (Act p w))
    (F : A → Prop) (lift : W → A)
    (sound : ∀ w, Val w → Guard w → F (lift w))
    (w : W) (hw : Val w) (p : P) (hp : Guard (Act p w)) :
    ∃ a, F a := ⟨lift (Act p w),sound _ (satPres p w hw) hp⟩

theorem stored_orbit_fresh {O : Type} (Stored Reach Compatible : O → Prop)
    (yes : Prop)
    (covered : ∀ o, Stored o → Reach o → Compatible o → yes)
    (o : O) (hr : Reach o) (hc : Compatible o) (hn : ¬ yes) :
    ¬ Stored o := fun hs => hn (covered o hs hr hc)

theorem quotient_retrieval {W C : Type} (Val Guard : W → Prop)
    (Q : C → Prop) (lift : C → W)
    (checked : ∀ c, Q c → Val (lift c) ∧ Guard (lift c))
    (c : C) (h : Q c) : ∃ w, Val w ∧ Guard w := ⟨lift c,checked c h⟩

theorem unique_core_preserved {W K : Type} (Val : W → Prop)
    (Core : K → Prop) (proj : W → K)
    (correct : ∀ w, Val w → Core (proj w))
    (unique : ∀ x y, Core x → Core y → x=y)
    (w h : W) (hw : Val w) (hh : Val h) : proj w = proj h :=
  unique _ _ (correct _ hw) (correct _ hh)

theorem nonlinear_guard_boundary {W : Type} (H : W → Prop) :
    (∃ w, True ∧ H w) ↔ ∃ w, H w := by
  constructor
  · rintro ⟨w,_,h⟩
    exact ⟨w,h⟩
  · rintro ⟨w,h⟩
    exact ⟨w,True.intro,h⟩

#print axioms residual_bit
#print axioms annihilator_necessity
#print axioms guarded_lift
#print axioms stored_orbit_fresh
#print axioms quotient_retrieval
#print axioms unique_core_preserved
#print axioms nonlinear_guard_boundary
end Z2035
