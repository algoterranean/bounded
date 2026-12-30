import NativeSpaced2666
import Convolve2684
namespace ATG.G2692
open ATG.BinaryPVCut ATG.BinaryPVFormation
open ATG.G2684
noncomputable section

theorem exact_rep (B n:Nat) : rep B n=D2666.space B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1+B*rep B n=1+B*D2666.space B n
    rw [ih]

/-- Both factors here are the actual historical formed repeated block
source, not a separately postulated periodic integer oracle. -/
theorem actual_repeat_product (g h n U V:Nat)
    (hu:U<2^n.size) (hv:V<2^n.size) :
    evalCode .mul ![evalCode D2666.repeatCode (push g ![n,U]),
       evalCode D2666.repeatCode (push h ![n,V])] =
    pack (2^n.size) (rawColumns ((U*V)%2^n.size)
      ((U*V)/2^n.size) g.size h.size) := by
  change evalCode D2666.repeatCode (push g ![n,U])*
    evalCode D2666.repeatCode (push h ![n,V])=_
  rw [D2666.repeatCode_exact g n U hu,D2666.repeatCode_exact h n V hv,
      raw_product (2^n.size) U V g.size h.size (Nat.two_pow_pos _),
      exact_rep,exact_rep]

#print axioms exact_rep
#print axioms actual_repeat_product
end
end ATG.G2692
