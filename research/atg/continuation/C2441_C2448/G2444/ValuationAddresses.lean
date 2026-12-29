import ValuationList
namespace G2444
open G2436 ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open PNP.TM PNP.Strings PNP.Complexity
noncomputable section

theorem valuation_chart {n k} (tm : TM k) (width time : Polynomial) (x : Args n) (w : Nat) :
 (valuationWord tm width time x w)[0]?.getD false=true := by
 have hi:0<(valuationWord tm width time x w).length := by rw [valuationWord_length];omega
 apply (valuationWord_bit tm width time x w 0 hi).mpr
 simp [valuationTruth]

theorem valuation_input {n k} (tm : TM k) (width time : Polynomial) (x : Args n) (w j : Nat)
 (hj : j<width.eval (rawTuple x).length) :
 (valuationWord tm width time x w)[j+1]?.getD false=true ↔
 (paddedBits (width.eval (rawTuple x).length) w)[j]?.getD false=true := by
 have hi:j+1<(valuationWord tm width time x w).length := by rw [valuationWord_length];omega
 rw [show (valuationWord tm width time x w)[j+1]?.getD false=true ↔
     valuationTruth tm (encodeSD (rawTuple x) (paddedBits (width.eval (rawTuple x).length) w))
       (width.eval (rawTuple x).length) _ _ w (j+1) from valuationWord_bit tm width time x w (j+1) hi]
 simp only [valuationTruth,show j+1≠0 by omega,if_false,show j+1<width.eval (rawTuple x).length+1 by omega,if_true,Nat.add_sub_cancel]
 exact padded_bit _ _ _

theorem valuation_row {n k} (tm : TM k) (width time : Polynomial) (x : Args n) (w t j : Nat)
 (ht : t≤time.eval (encodeSD (rawTuple x) (paddedBits (width.eval (rawTuple x).length) w)).length)
 (hj : j<rowWidth k ((encodeSD (rawTuple x) (paddedBits (width.eval (rawTuple x).length) w)).length+
     time.eval (encodeSD (rawTuple x) (paddedBits (width.eval (rawTuple x).length) w)).length+1)) :
 let d:=width.eval (rawTuple x).length
 let raw:=encodeSD (rawTuple x) (paddedBits d w)
 let T:=time.eval raw.length
 let B:=raw.length+T+1
 let F:=rowWidth k B
 (valuationWord tm width time x w)[d+1+t*F+j]?.getD false=true ↔
 rowTruth B (steps tm (initConfig tm raw) t) j := by
 dsimp only
 let d:=width.eval (rawTuple x).length
 let raw:=encodeSD (rawTuple x) (paddedBits d w)
 let T:=time.eval raw.length
 let B:=raw.length+T+1
 let F:=rowWidth k B
 let i:=d+1+t*F+j
 have hj' : j<F := hj
 have hF:0<F:=by omega
 have ht' : t≤T := ht
 have hi : i<(valuationWord tm width time x w).length := by
   rw [valuationWord_length]
   change d+1+t*F+j<d+1+(T+1)*F
   have h:=Nat.mul_le_mul_right F ht'
   rw [Nat.add_mul,Nat.one_mul]
   omega
 have he:=valuationWord_bit tm width time x w i hi
 dsimp only at he
 change (valuationWord tm width time x w)[i]?.getD false=true ↔ rowTruth B (steps tm (initConfig tm raw) t) j
 rw [he]
 change valuationTruth tm raw d T B w i ↔ _
 unfold valuationTruth
 rw [if_neg (by dsimp [i];omega),if_neg (by dsimp [i];omega)]
 have haddr : i-(d+1)=t*F+j := by dsimp [i];omega
 have hd:(t*F+j)/F=t := by rw [Nat.mul_comm t F,Nat.add_comm,Nat.add_mul_div_left _ _ hF,Nat.div_eq_of_lt hj',Nat.zero_add]
 have hm:(t*F+j)%F=j := by rw [Nat.mul_comm t F,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj']
 change rowTruth B (steps tm (initConfig tm raw) ((i-(d+1))/F)) ((i-(d+1))%F) ↔ _
 rw [haddr,hd,hm]

#print axioms valuation_chart
#print axioms valuation_input
#print axioms valuation_row
end
end G2444
