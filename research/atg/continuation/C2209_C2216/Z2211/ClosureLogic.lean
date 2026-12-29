import Std
namespace Z2211

-- Actual raw operators supply each projection premise; the proof interpreter
-- uses only this finite fixed structural grammar, not arbitrary FP code.
inductive ReceiptTree (W:Type) where
| leaf (R:W→Prop) (decode:W→W)
| unary (guard:W→Prop) (project:W→W) (child:ReceiptTree W)
| select (guard:W→Prop) (which:W→Bool) (leftProj rightProj:W→W) (left right:ReceiptTree W)

def rel {W:Type} :ReceiptTree W→W→Prop
| .leaf R _,w=>R w
| .unary g p t,w=>g w ∧ rel t (p w)
| .select g b p q l r,w=>g w ∧ if b w then rel r (q w) else rel l (p w)

def decode {W:Type}:ReceiptTree W→W→W
| .leaf _ d,w=>d w
| .unary _ p t,w=>decode t (p w)
| .select _ b p q l r,w=>if b w then decode r (q w) else decode l (p w)

def good {W:Type} (A:W→Prop):ReceiptTree W→Prop
| .leaf R d=>∀ w,R w→A (d w)
| .unary _ _ t=>good A t
| .select _ _ _ _ l r=>good A l ∧ good A r

theorem structural_projection {W:Type} (A:W→Prop) (t:ReceiptTree W) (h:good A t):
 ∀ w,rel t w→A (decode t w) := by
 induction t with
 | leaf R d=>exact h
 | unary g p t ih=>
   intro w hw;exact ih h (p w) hw.2
 | select g b p q l r ihl ihr=>
   intro w hw
   have hg:good A l ∧ good A r:=h
   have hr:g w ∧ (if b w then rel r (q w) else rel l (p w)):=hw
   cases hb:b w
   · simpa only [decode,hb,if_false] using ihl hg.1 (p w) (by simpa [hb] using hr.2)
   · simpa only [decode,hb,if_true] using ihr hg.2 (q w) (by simpa [hb] using hr.2)

theorem structural_omission {W:Type} (A:W→Prop) (t:ReceiptTree W) (h:good A t)
 (omitted:∀ w,¬A w):∀ w,¬rel t w := by
 intro w hw;exact omitted _ (structural_projection A t h w hw)

-- Positive transforms project the witness evidence in the opposite
-- direction. Dominated unknown branches need no extra witness/receipt.
theorem and_positive {F G H:Type} (A:F→Prop) (B:G→Prop) (C:H→Prop)
 (join:F→G→H) (correct:∀ f g,A f→B g→C (join f g)) (f:F) (g:G) (hf:A f) (hg:B g):
 ∃ h,C h:=⟨join f g,correct f g hf hg⟩
theorem or_positive_left {F H:Type} (A:F→Prop) (C:H→Prop) (lift:F→H)
 (correct:∀ f,A f→C (lift f)) (f:F) (hf:A f):∃ h,C h:=⟨lift f,correct f hf⟩

inductive Shape where
| leaf (payload:Nat)
| unary (child:Shape)
| binary (left right:Shape)

def minRaw :Shape→Nat
| .leaf k=>k
| .unary s=>minRaw s+1
| .binary s t=>minRaw s+minRaw t+1
def nodes :Shape→Nat
| .leaf _=>1
| .unary s=>1+nodes s
| .binary s t=>1+nodes s+nodes t

theorem nodes_paid (t:Shape):nodes t≤2*minRaw t+1 := by
 induction t with
 | leaf p=>simp [nodes,minRaw]
 | unary s ih=>simp only [nodes,minRaw];omega
 | binary s t ihs iht=>simp only [nodes,minRaw];omega

theorem paid_record_sum (t:Shape) (N bound actual:Nat) (hr:minRaw t≤N)
 (hc:actual≤nodes t*bound):actual≤(2*N+1)*bound := by
 have h: nodes t≤2*N+1:=by have h:=nodes_paid t;omega
 exact Nat.le_trans hc (Nat.mul_le_mul_right bound h)

theorem cube_bound (N K:Nat) (hn:1≤N) (hc:K≤(2*N+1)*(5*(N+2)^2)+1):
 K≤11*(N+2)^3 := by
 have hn2:2*N+1≤2*(N+2):=by omega
 have h:=Nat.mul_le_mul_right (5*(N+2)^2) hn2
 have hp:2*(N+2)*(5*(N+2)^2)=10*(N+2)^3:=by
   simp only [Nat.pow_succ,Nat.pow_zero]
   calc
     _ = (2*5)*((N+2)*((N+2)*(N+2))) := by ac_rfl
     _ = _ := by simp only [show 2*5=10 by decide,Nat.one_mul,Nat.mul_assoc]
 rw [hp] at h
 have h1:1≤(N+2)^3:=Nat.one_le_pow _ _ (by omega)
 omega

#print axioms structural_projection
#print axioms structural_omission
#print axioms and_positive
#print axioms or_positive_left
#print axioms nodes_paid
#print axioms paid_record_sum
#print axioms cube_bound
end Z2211
