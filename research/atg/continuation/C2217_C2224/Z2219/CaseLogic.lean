import Std
namespace Z2219

-- Fixed shared-selector interpretation. Actual raw guards give the
-- selected-branch projection; no disjoint witness blocks are needed.
theorem case_relative_negative {n:Nat} {W A:Type}
 (Root:W→Prop) (Branch:Fin n→W→Prop)
 (Anchor:A→Prop) (sel:W→Fin n) (pr:Fin n→W→W) (d:Fin n→W→A)
 (transport:∀ w,Root w→Branch (sel w) (pr (sel w) w))
 (branches:∀ i w,Branch i w→Anchor (d i w)):
 ∀ w,Root w→Anchor (d (sel w) (pr (sel w) w)) := by
 intro w h
 exact branches _ _ (transport w h)

theorem case_positive_lift {n:Nat} {W:Type} (Root:W→Prop)
 (Branch:Fin n→W→Prop) (lift:Fin n→W→W)
 (correct:∀ i w,Branch i w→Root (lift i w))
 (i:Fin n) (w:W) (h:Branch i w):∃ v,Root v := ⟨lift i w,correct i w h⟩

theorem absolute_holonomy_leaf {W A:Type} (Net:W→Prop) (Anchor:A→Prop)
 (contradiction:∀ w,¬Net w) (d:W→A):
 ∀ w,Net w→Anchor (d w) := by
 intro w hw;exact False.elim (contradiction w hw)

theorem mixed_case_omission {n:Nat} {W A:Type}
 (Root:W→Prop) (Branch:Fin n→W→Prop)
 (Anchor:A→Prop) (sel:W→Fin n) (pr:Fin n→W→W) (d:Fin n→W→A)
 (transport:∀ w,Root w→Branch (sel w) (pr (sel w) w))
 (branches:∀ i, (∀ w,¬Branch i w) ∨ (∀ w,Branch i w→Anchor (d i w)))
 (omitted:∀ a,¬Anchor a):
 ∀ w,¬Root w := by
 intro w hw
 have h:=transport w hw
 rcases branches (sel w) with h0|h1
 · exact h0 _ h
 · exact omitted _ (h1 _ h)

-- Paid branch markers add at least one unit per explicit child; sum
-- of subordinate node bounds thus pays the variadic node.
theorem list_node_bound (pairs:List (Nat×Nat))
 (bounds:∀ p∈pairs,p.2≤2*p.1+1):
 (pairs.map Prod.snd).sum≤2*(pairs.map Prod.fst).sum+pairs.length := by
 induction pairs with
 | nil=>simp
 | cons p ps ih=>
   have h0:=bounds p (List.Mem.head _)
   have hs:=ih (fun x hx=>bounds x (List.Mem.tail _ hx))
   simp only [List.map_cons,List.sum_cons,List.length_cons]
   omega

theorem variadic_paid (pairs:List (Nat×Nat))
 (bounds:∀ p∈pairs,p.2≤2*p.1+1):
 1+(pairs.map Prod.snd).sum≤2*((pairs.map Prod.fst).sum+pairs.length)+1 := by
 have h:=list_node_bound pairs bounds
 omega

-- Same cap6 as Z2211 despite explicit HOL descriptors.
theorem common_cap6 (N K:Nat) (hn:1≤N)
 (hc:K≤(2*N+1)*(13*(N+2)^2)+1):
 K≤(N+2)^6 := by
 have ht:2*N+1≤2*(N+2):=by omega
 have hp:=Nat.mul_le_mul_right (13*(N+2)^2) ht
 have he:2*(N+2)*(13*(N+2)^2)=26*(N+2)^3:=by
   simp only [Nat.pow_succ,Nat.pow_zero]
   calc
     _ = (2*13)*((N+2)*((N+2)*(N+2))) := by ac_rfl
     _ = _ := by simp only [show 2*13=26 by decide,Nat.one_mul,Nat.mul_assoc]
 rw [he] at hp
 have hone:1≤(N+2)^3:=Nat.one_le_pow _ _ (by omega)
 have h27:K≤27*(N+2)^3:=by omega
 have hpow:27≤(N+2)^3:=Nat.pow_le_pow_left (by omega : 3≤N+2) 3
 have hmul:=Nat.mul_le_mul_right ((N+2)^3) hpow
 rw [←Nat.pow_add] at hmul
 exact Nat.le_trans h27 hmul

#print axioms case_relative_negative
#print axioms case_positive_lift
#print axioms absolute_holonomy_leaf
#print axioms mixed_case_omission
#print axioms list_node_bound
#print axioms variadic_paid
#print axioms common_cap6
end Z2219
