import Std
namespace Root2039
theorem step_count (p a m t η : Nat)
  (ha : a ≤ p) (hm : 2*m + η ≥ a) (ht : t = p-a+m) :
  2*t + η ≥ p := by omega
theorem repeat_keeps_good {F : Type} (truth sign : F → Bool)
 (x y : F) (same : x=y) (hx : truth x=sign x) :
 truth y=sign y := by rw [← same]; exact hx
theorem separate_yes {W : Type} (V : W → Prop) (s : Bool)
 (good : s = true → ∃ w, V w) (hs : s = true) :
 ∃ w, V w := good hs
theorem nonzero_survivors (p η : Nat) (h : 0<p) (hη:η<p)
 (t : Nat) (ht : p ≤ 2*t+η) : 0<t := by omega
theorem first_key_determines {F : Type} (f g : F) (s : F → Bool)
 (h : f=g) : s f=s g := by rw [h]
#print axioms step_count
#print axioms repeat_keeps_good
#print axioms separate_yes
#print axioms nonzero_survivors
#print axioms first_key_determines
end Root2039
