import NativeArithmetic
import NativeSharpActual
import AdvicePaidPower
namespace G2428
open ATG.AdviceNative2431
noncomputable section

def fullArith (U : Ultrafilter Nat) : G2420.ArithOps (fullG U) where
 minRep := ATG.AdviceNative2431.represented_min U
 appendRep := represented_append U
 digitRep := fun hb hp hk ht hpaid =>
   represented_mod U (represented_div U hp (represented_paid_power U hb hk ht hpaid)) hb
 add := represented_add U
 mul := represented_mul U
 sub := represented_sub U
 div := represented_div U
 mod := represented_mod U
 powLen := represented_powLen_G U

theorem fullS2Final (U : Ultrafilter Nat) {D : G2420.Hull.Solver (fullG U)}
 (C : Compiler (fullBridge U) D (fullArith U)) :
 ATG.SevenNativeTheory2423.Models (fullHull U).model ATG.SevenNativeTheory2423.S2PlusExtra :=
 fullS2Models_actual U C

#print axioms fullS2Final
#print axioms fullArith
end
end G2428
