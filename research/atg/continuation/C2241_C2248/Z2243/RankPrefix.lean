import Std
namespace Z2243
theorem prefix_transport {W L:Type}(Val:L→W→Prop) (xs ys:List L)
 (w:W) (h:∀c∈xs++ys,Val c w) : ∀c∈xs,Val c w :=
 fun c hc=>h c (List.mem_append_left ys hc)
theorem relative_prefix {W A L:Type} (root sub:List L→W→Prop)
 (anchor:A→Prop) (pr:W→W) (d:W→A)
 (xs ys:List L)
 (transport:∀w,root (xs++ys) w→sub xs (pr w))
 (neg:∀w,sub xs w→anchor (d w)) :
 ∀w,root (xs++ys) w→anchor (d (pr w)) :=
 fun w h=>neg _ (transport w h)
theorem absolute_rank_leaf {W A:Type}(Valid:W→Prop)(Anchor:A→Prop)
 (neg:∀w,¬Valid w) (d:W→A) : ∀w,Valid w→Anchor (d w) :=
 fun w h=>False.elim (neg w h)
theorem charged_prefix_nodes (n s c:Nat) (hs:1≤s) (hc:c≤2*n+1) :
 c+1≤2*(n+s)+1 := by omega
theorem rado_record_bound (n:Nat) :
 16*n*n+24*n+19≤16*(n+2)^2 := by
 simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add]
 simp only [Nat.mul_assoc,Nat.mul_comm]
 simp only [←Nat.mul_assoc]
 omega
theorem old_cap_bound (n:Nat) (hn:8≤n) :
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
#print axioms prefix_transport
#print axioms relative_prefix
#print axioms absolute_rank_leaf
#print axioms charged_prefix_nodes
#print axioms rado_record_bound
#print axioms old_cap_bound
end Z2243
