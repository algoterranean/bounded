import TruePrefix3526
import PaidCarrier3454

namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVCut ATG.BinaryPVCompare
open ATG.TwoSorted
open ATG.BinaryPVLiteralGrammar
noncomputable section
set_option maxHeartbeats 3000000

theorem UOpen_order {P:Structure}(HU:UOpen P)(H:SmallFacts P):OrderFacts (lenModel P H):=by
  constructor
  · intro a
    exact HU (n:=1) (.le (.var 0) (.var 0)) (fun x=>by change x 0≤x 0;omega) ![a.val]
  · intro a b c h1 h2
    exact HU (n:=3) (.imp (.and (.le (.var 0) (.var 1)) (.le (.var 1) (.var 2))) (.le (.var 0) (.var 2)))
      (fun x=>by change x 0≤x 1∧x 1≤x 2→x 0≤x 2;omega) ![a.val,b.val,c.val] ⟨h1,h2⟩
  · intro a;exact UOpen_zero_le HU a.val
  · intro a b
    have hh:=HU (n:=2) (.le (.var 0) (add (.var 0) (.var 1)))
      (fun x=>by change x 0≤x 0+x 1;omega) ![a.val,b.val]
    change P.le a.val (value P (add (.var 0) (.var 1)) ![a.val,b.val]) at hh
    rw [value_add] at hh;exact hh
  · intro a b
    have hh:=HU (n:=2) (.le (.var 1) (add (.var 0) (.var 1)))
      (fun x=>by change x 1≤x 0+x 1;omega) ![a.val,b.val]
    change P.le b.val (value P (add (.var 0) (.var 1)) ![a.val,b.val]) at hh
    rw [value_add] at hh;exact hh
  · intro a b c d h1 h2
    have hh:=HU (n:=4) (.imp (.and (.le (.var 0) (.var 2)) (.le (.var 1) (.var 3)))
      (.le (add (.var 0) (.var 1)) (add (.var 2) (.var 3))))
      (fun x=>by change x 0≤x 2∧x 1≤x 3→x 0+x 1≤x 2+x 3;omega)
      ![a.val,b.val,c.val,d.val] ⟨h1,h2⟩
    change P.le (value P (add (.var 0) (.var 1)) ![a.val,b.val,c.val,d.val])
      (value P (add (.var 2) (.var 3)) ![a.val,b.val,c.val,d.val]) at hh
    rw [value_add,value_add] at hh;exact hh
  · intro a b c d h1 h2
    have hh:=HU (n:=4) (.imp (.and (.le (.var 0) (.var 2)) (.le (.var 1) (.var 3)))
      (.le (mul (.var 0) (.var 1)) (mul (.var 2) (.var 3))))
      (fun x=>by change x 0≤x 2∧x 1≤x 3→x 0*x 1≤x 2*x 3; exact fun h=>Nat.mul_le_mul h.1 h.2)
      ![a.val,b.val,c.val,d.val] ⟨h1,h2⟩
    change P.le (value P (mul (.var 0) (.var 1)) ![a.val,b.val,c.val,d.val])
      (value P (mul (.var 2) (.var 3)) ![a.val,b.val,c.val,d.val]) at hh
    rw [value_mul,value_mul] at hh;exact hh

theorem value_sh (P:Structure){n:Nat}(a b:Term n)(x:Env P n):
    value P (sh a b) x=P.func .smash ![value P a x,value P b x]:=by
  change P.func .smash (fun j=>value P (![a,b] j) x)=_
  rw [value_vec2]

theorem sum_carrier_standard (x:Args 2):
    standardEval x (.le (add (len (.var 0)) (len (.var 1))) (len (sumCarrier (.var 0) (.var 1)))):=by
  change (x 0).size+(x 1).size≤(smash (x 0) 1 * smash (x 1) 1).size
  simp [smash,←pow_add,Nat.size_pow]

theorem prod_carrier_standard (x:Args 2):
    standardEval x (.le (mul (len (.var 0)) (len (.var 1))) (len (prodCarrier (.var 0) (.var 1)))):=by
  change (x 0).size*(x 1).size≤(smash (x 0) (x 1)).size
  simp [smash,Nat.size_pow]

theorem UOpen_carriers {P:Structure}(HU:UOpen P)(H:SmallFacts P):CarrierLaws (lenBridge P H):=by
  constructor
  · intro n x; exact UOpen_zero_le HU _
  · intro n x
    change P.le (smallOne P) (L P (value P one x))
    rw [value_one]
    have h:=HU (n:=0) (.le one (len one)) (fun x=>by change 1≤Nat.size 1; rw [Nat.size_one]) Fin.elim0
    change P.le (value P one Fin.elim0) (L P (value P one Fin.elim0)) at h
    rwa [value_one] at h
  · intro n x u v
    have hh:=HU _ sum_carrier_standard ![value P u x,value P v x]
    change P.le (value P (add (len (.var 0)) (len (.var 1))) ![value P u x,value P v x])
      (L P (value P (sumCarrier (.var 0) (.var 1)) ![value P u x,value P v x])) at hh
    simp only [value_add,value_len,sumCarrier,value_mul,value_sh,value_one] at hh
    change P.le (plus P (L P (value P u x)) (L P (value P v x))) (L P (value P (sumCarrier u v) x))
    simp only [sumCarrier,value_mul,value_sh,value_one]
    exact hh
  · intro n x u v
    have hh:=HU _ prod_carrier_standard ![value P u x,value P v x]
    change P.le (value P (mul (len (.var 0)) (len (.var 1))) ![value P u x,value P v x])
      (L P (value P (prodCarrier (.var 0) (.var 1)) ![value P u x,value P v x])) at hh
    simp only [value_mul,value_len,prodCarrier,value_sh] at hh
    change P.le (times P (L P (value P u x)) (L P (value P v x))) (L P (value P (prodCarrier u v) x))
    simp only [prodCarrier,value_sh]
    exact hh
#print axioms UOpen_order
#print axioms UOpen_carriers
end
end G3510
