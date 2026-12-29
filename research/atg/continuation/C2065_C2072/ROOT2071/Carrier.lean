import Std
namespace Root2071
theorem cap_dominates (R B F C : Nat) (h : R≤B) :
 R*(F+2)^C ≤ B*(F+2)^C := Nat.mul_le_mul_right _ h
theorem positive_failure_conflict {F W H : Type}
 (V : F → W → Prop) (Good : F → H → Prop) (Fail : F → H → Prop)
 (search : ∀ f w, V f w → ∃ h, Good f h)
 (cons : ∀ f h k, Good f h → Fail f k → False)
 (f : F) (w : W) (p : H) (hw : V f w) (hp : Fail f p) : False := by
  obtain ⟨h,hh⟩ := search f w hw
  exact cons f h p hh hp
theorem no_false_yes {F W H : Type} (V : F → W → Prop)
 (yes : H → Prop) (out : H → W)
 (f : F) (h : H) (hy : yes h) (sound : yes h → V f (out h))
 (neg : ∀ w, ¬V f w) : False := neg _ (sound hy)
theorem direct_inversion_failure {X Y Z : Type} (f : X → Y)
 (Rel : Y → Z → Prop) (decode : Z → X)
 (lift : ∀ y z, Rel y z → f (decode z)=y)
 (get : Y → Option Z) (x : X)
 (bad : ∀ z, get (f x)=some z → f (decode z)≠f x) :
 ∀ z, get (f x)=some z → ¬Rel (f x) z := by
  intro z h hr
  exact bad z h (lift _ _ hr)
theorem guard_cap (d l a n q : Nat) (h : d*l≤a*n) :
 d*(l*q)≤(a*n)*q := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right q h
theorem enumeration_budget (n k r : Nat) (hr : r≤n^k) :
 r*n≤n^(k+1) := by
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul_right n hr
theorem positive_negative_exhaustive {F W : Type} (V : F → W → Prop)
 (test : F → Bool) (id : ∀ f w, V f w → test f=true)
 (f : F) (h : test f=false) : ∀ w, ¬V f w := by
  intro w hw
  have t:=id f w hw
  rw [h] at t
  contradiction
#print axioms cap_dominates
#print axioms positive_failure_conflict
#print axioms no_false_yes
#print axioms direct_inversion_failure
#print axioms guard_cap
#print axioms enumeration_budget
#print axioms positive_negative_exhaustive
end Root2071
