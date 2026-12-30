import Std
namespace Z2259
-- Each actual target coordinate comes from a particular source row;
-- it uses exactly the source row's chosen pad component and response.
theorem component_copy {Row I K X P:Type}
 (challenge:Row→K→X) (pad:I→K→X) (response:Row→K→P)
 (index:Row→I) (accept:X→X→P→Prop)
 (h:∀ j k,accept (challenge j k) (pad (index j) k) (response j k))
 (choice:K→Row) :
 ∀k,accept (challenge (choice k) k) (pad (index (choice k)) k) (response (choice k) k) :=
 fun k=> h (choice k) k
theorem palette_exists {Row I K:Type}(index:Row→I)(choice:K→Row):
 ∃ palette:K→I,∀k,palette k=index (choice k) := ⟨fun k=>index (choice k),fun _=>rfl⟩
theorem relative_cart_leaf {S A W:Type}
 (ValS:S→W→Prop)(ValA:A→W→Prop)(s:S)(a:A)
 (decode:W→W)(h:∀w,ValS s w→ValA a (decode w))
 (omitted:∀w,¬ValA a w):∀w,¬ValS s w :=
 fun w hw=>omitted _ (h w hw)
theorem record_bound (n:Nat) :
 2*n*n+11≤24*(n+2)^3 := by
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
#print axioms component_copy
#print axioms palette_exists
#print axioms relative_cart_leaf
#print axioms record_bound
#print axioms common_paid_cap
end Z2259
