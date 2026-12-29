import Std
namespace Z2235
theorem actual_pc_leaf {A W Row:Type}
 (root:W→Prop) (sat:Row→W→Prop) (one:Row)
 (checked:List Row) (endOne:one∈checked)
 (transport:∀ w,root w→∀ r∈checked,sat r w)
 (contradiction:∀w,¬sat one w)
 (Anchor:A→Prop) (decode:W→A) :
 ∀w,root w→Anchor (decode w) := by
 intro w hw
 exact False.elim (contradiction w (transport w hw one endOne))
theorem checked_prefix {W R:Type} (eval:R→W→Prop) (rs:List R)
 (valid:∀r∈rs,∀w,eval r w)
 (i:Nat) (hi:i<rs.length) : ∀w,eval rs[i] w :=
 fun w=>valid _ (List.getElem_mem hi) w
theorem actual_weight_two (a b:Bool) :
 (Bool.xor a b=false ∧ (a && b)=true) ↔ (a=true ∧ b=true) := by
 cases a <;> cases b <;> decide
theorem graph_record_budget (n:Nat) :
 44*n*n+84*n+27≤24*(n+2)^3 := by
 simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add]
 simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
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
#print axioms actual_pc_leaf
#print axioms checked_prefix
#print axioms actual_weight_two
#print axioms graph_record_budget
#print axioms common_paid_cap
end Z2235
