import Std
namespace Z2227
theorem absolute_leaf_safe {A F W: Type} (ValA:A→W→Prop) (ValF:F→W→Prop)
 (a:A) (f:F) (decode:W→W) (neg:∀w,¬ValF f w) :
 ∀w,ValF f w→ValA a (decode w) := by
 intro w hw
 exact False.elim (neg w hw)
theorem chosen_branch_refutes {X B:Type} (base:X→Prop) (guard:X→Prop)
 (sel:X→B) (rel:B→X→Prop) (exactBranch:∀x,base x→guard x→rel (sel x) x)
 (negative:∀b x,¬rel b x) : ¬∃x,base x ∧ guard x := by
 intro h
 obtain ⟨x,hb,hg⟩:=h
 exact negative (sel x) x (exactBranch x hb hg)
theorem mixed_negative {W I:Type} (j:W→I) (u:I→W→Prop) (lift:I→W→W)
 (root anchor:W→Prop) (p:W→W)
 (projection:∀w,root w→u (j w) (lift (j w) w))
 (child:∀i w,u i w→anchor (p w)) :
 ∀w,root w→anchor (p (lift (j w) w)) :=
 fun w h=>child _ _ (projection w h)
theorem paid_masks (n r rows:Nat) (hr:r≤n*n) (he:rows≤3*n) :
 r*(2*rows+1)≤6*n^3+n*n := by
 have h:=Nat.mul_le_mul hr (show 2*rows+1≤6*n+1 by omega)
 simpa [Nat.pow_succ,Nat.pow_zero,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
theorem descriptor_bound (n:Nat) :
 24*n^3+44*n*n+80*n+19≤24*(n+2)^3 := by
 simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add]
 simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
 simp only [←Nat.mul_assoc]
 omega
theorem cap_preserved (n:Nat) (hn:8≤n) :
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
#print axioms absolute_leaf_safe
#print axioms chosen_branch_refutes
#print axioms mixed_negative
#print axioms paid_masks
#print axioms descriptor_bound
#print axioms cap_preserved
end Z2227
