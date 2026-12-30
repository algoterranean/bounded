import Std
namespace Z2251
theorem shared_negative {U X W:Type}
 (rawVal:W→Prop) (parameter:W→U) (selection:W→X)
 (law:U→X→Prop) (transport:∀w,rawVal w→law (parameter w) (selection w))
 (pointwise:∀u x,¬law u x) : ∀w,¬rawVal w :=
 fun w hw=>pointwise _ _ (transport w hw)
theorem absolute_symbolic_leaf {U X W A:Type}
 (rawVal:W→Prop) (parameter:W→U) (selection:W→X)
 (law:U→X→Prop) (transport:∀w,rawVal w→law (parameter w) (selection w))
 (pointwise:∀u x,¬law u x) (anchor:A→Prop) (d:W→A) :
 ∀w,rawVal w→anchor (d w) :=
 fun w hw=>False.elim (shared_negative rawVal parameter selection law transport pointwise w hw)
theorem shared_coeff_covered {U I V:Type}
 (coefficient:U→I→V) (basis_span:U→V→Prop)
 (all:∀u i,basis_span u (coefficient u i))
 (u:U) (i:I) : basis_span u (coefficient u i) :=
 all u i
theorem descriptor_budget (n:Nat) :
 28*n*n+32*n+21≤24*(n+2)^3 := by
 simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add]
 simp only [Nat.mul_assoc,Nat.mul_comm]
 simp only [←Nat.mul_assoc]
 omega
theorem common_paid_cap (n:Nat) (hn:8≤n) :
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
#print axioms shared_negative
#print axioms absolute_symbolic_leaf
#print axioms shared_coeff_covered
#print axioms descriptor_budget
#print axioms common_paid_cap
end Z2251
