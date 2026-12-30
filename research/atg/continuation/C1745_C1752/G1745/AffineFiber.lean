import Std
namespace G1745
theorem xorRow (a b x y : Bool) (h : a = x) (k : b = y) :
    Bool.xor a b = Bool.xor x y := by rw [h,k]
theorem xorCancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> decide
theorem forwardProjection {F G W V : Type} (valF : F → W → Prop)
    (valG : G → V → Prop) (f : F) (g : G) (transport : W → V)
    (h : ∀ w, valF f w → valG g (transport w))
    (negG : ∀ v, ¬ valG g v) : ∀ w, ¬ valF f w :=
  fun w hw => negG _ (h w hw)
theorem reverseProjection {F G W V : Type} (valF : F → W → Prop)
    (valG : G → V → Prop) (f : F) (g : G) (lift : V → W)
    (h : ∀ v, valG g v → valF f (lift v))
    (negF : ∀ w, ¬ valF f w) : ∀ v, ¬ valG g v :=
  fun v hv => negF _ (h v hv)
end G1745
#print axioms G1745.xorRow
#print axioms G1745.xorCancel
#print axioms G1745.forwardProjection
#print axioms G1745.reverseProjection
