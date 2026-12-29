import Std
namespace Z2275
theorem pair_shift_xor (a b d:Bool) :
 ((a ^^ d) ^^ (b ^^ d))=(a ^^ b) := by
 cases a <;> cases b <;> cases d <;> decide
theorem two_translates_zero (a b d e:Bool) :
 (((a ^^ d) ^^ (b ^^ d)) ^^ ((a ^^ e) ^^ (b ^^ e)))=false := by
 rw[pair_shift_xor,pair_shift_xor]
 cases a <;> cases b <;> decide
theorem coordinate_transport {R B P:Type}
 (V:(B→Bool)→P→Prop)(r z:R→B→Bool)(p:R→P)(delta:B→Bool)
 (h:∀j,V (fun k=>r j k ^^ z j k) (p j)) (j:R):
 V (fun k=>(r j k ^^ delta k) ^^ (z j k ^^ delta k)) (p j) := by
 have e:(fun k=>(r j k ^^ delta k) ^^ (z j k ^^ delta k))=(fun k=>r j k ^^ z j k) := by
  funext k
  exact pair_shift_xor (r j k) (z j k) (delta k)
 rw[e];exact h j
theorem joint_relative {W I:Type}(Root:W→Prop)(Left Right:W→Prop)
 (pL pR:W→W)(d:W→W→I×W)(BankVal:I→W→Prop)
 (h:∀w,Root w→Left (pL w) ∧ Right (pR w))
 (splice:∀a b,Left a→Right b→BankVal (d a b).1 (d a b).2)
 (hOmit:∀i w,¬BankVal i w):∀w,¬Root w := by
 intro w hw
 have hs:=h w hw
 exact hOmit _ _ (splice _ _ hs.1 hs.2)
theorem record_bound (n:Nat):2*n*n+13≤24*(n+2)^3 := by
 simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add]
 simp only [Nat.mul_assoc,Nat.mul_comm]
 simp only [←Nat.mul_assoc]
 omega
theorem common_cap (n:Nat) (hn:8≤n) :
 (2*n+1)* (24*(n+2)^3)+1≤(n+2)^6 := by
 have h1:2*n+1≤2*(n+2) := by omega
 have h2:49≤(n+2)^2 := by
  have x:7≤n+2:=by omega
  simpa [Nat.pow_succ] using Nat.mul_le_mul x x
 have h3:1≤(n+2)^4 := Nat.one_le_pow _ _ (by omega)
 have hp:=Nat.mul_le_mul_right (24*(n+2)^3) h1
 have he:2*(n+2)*(24*(n+2)^3)=48*(n+2)^4:=by
  simp only [Nat.pow_succ,Nat.pow_zero]
  calc
   _ = (2*24)*((n+2)*((n+2)*((n+2)*(n+2)))) := by ac_rfl
   _ = _ := by simp only [show 2*24=48 by decide,Nat.one_mul,Nat.mul_assoc]
 rw [he] at hp
 have h49:(2*n+1)*(24*(n+2)^3)+1≤49*(n+2)^4 := by omega
 have hl:=Nat.mul_le_mul_right ((n+2)^4) h2
 rw [←Nat.pow_add] at hl
 exact Nat.le_trans h49 hl
#print axioms pair_shift_xor
#print axioms two_translates_zero
#print axioms coordinate_transport
#print axioms joint_relative
#print axioms record_bound
#print axioms common_cap
end Z2275
