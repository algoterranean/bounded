import Std
namespace Z2267
theorem shift_preserves (x p d:Bool) : ((x ^^ d) ^^ (p ^^ d)) = (x ^^ p) := by
 cases x <;> cases p <;> cases d <;> decide
theorem component_projection {R K B P:Type}
 (V:(B→Bool)→P→Prop) (r z:R→K→B→Bool)(p:R→K→P)(delta:B→Bool)
 (h:∀j k,V (fun b=>r j k b ^^ z j k b) (p j k)) (j:R) (k:K):
 V (fun b=>(r j k b ^^ delta b) ^^ (z j k b ^^ delta b)) (p j k) := by
 have e:(fun b=>(r j k b ^^ delta b) ^^ (z j k b ^^ delta b))=(fun b=>r j k b ^^ z j k b):=by
  funext b
  exact shift_preserves (r j k b) (z j k b) (delta b)
 rw[e];exact h j k
theorem mixed_bank_or {W I:Type}
 (L R Root:W→Prop)(which:W→Bool)(projL projR:W→W)
 (idxL idxR:I)(BankVal:I→W→Prop)(dl dr:W→W)
 (transport:∀w,Root w→(if which w then R (projR w) else L (projL w)))
 (hL:∀w,L w→BankVal idxL (dl w))(hR:∀w,R w→BankVal idxR (dr w)):
 ∀w,Root w→∃i z,BankVal i z := by
 intro w hw
 have h:=transport w hw
 cases hh:which w
 · simp[hh] at h;exact ⟨idxL,dl (projL w),hL _ h⟩
 · simp[hh] at h;exact ⟨idxR,dr (projR w),hR _ h⟩
theorem bank_omitted {W I:Type}(Root:W→Prop)(decode:W→I×W)
 (BankVal:I→W→Prop)(h:∀w,Root w→BankVal (decode w).1 (decode w).2)
 (om:∀i w,¬BankVal i w):∀w,¬Root w :=
 fun w hw=>om _ _ (h w hw)
theorem paid_record (n:Nat):2*n*n+13≤24*(n+2)^3 := by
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
#print axioms shift_preserves
#print axioms component_projection
#print axioms mixed_bank_or
#print axioms bank_omitted
#print axioms paid_record
#print axioms common_paid_cap
end Z2267
