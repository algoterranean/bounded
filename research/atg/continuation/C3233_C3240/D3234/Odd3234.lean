import Std
namespace ATG.Odd3234

theorem cancellation (s : Int) : s + (-s) = 0 := by omega

theorem signed_mul_block (w u v : Int) :
    -w+v*u=0 ↔ w=v*u := by omega

theorem gaussian_sign (c a b : Int) :
    c=a+b → c+(-a)=b := by omega

def rangeGuard (n x : Nat) := x < n

theorem range_exact (q x : Nat) (guard : ∀ u, q ≤ u → u < 2^8 → x ≠ u)
    (hx : x < 2^8) : rangeGuard q x := by
  by_cases h : x < q
  · exact h
  · exfalso
    exact guard x (by omega) hx rfl

def oneHot (x y : Nat) := decide (x=y)

theorem distinct_selectors (x u v : Nat) (h:u≠v) :
    ¬(oneHot x u=true ∧ oneHot x v=true) := by
  simp [oneHot]
  intro hu hv
  exact h (hu.symm.trans hv)

theorem no_transport {X Y W V:Type}
    (r:X→W→Prop)(s:Y→V→Prop)(F:X→Y)(up:X→W→V)(x:X)
    (hu:∀w,r x w→s (F x) (up x w)) (hn:∀v,¬s (F x) v) :
    ∀w,¬r x w := fun w hw=>hn (up x w) (hu w hw)
#print axioms cancellation
#print axioms signed_mul_block
#print axioms gaussian_sign
#print axioms range_exact
#print axioms distinct_selectors
#print axioms no_transport
end ATG.Odd3234
