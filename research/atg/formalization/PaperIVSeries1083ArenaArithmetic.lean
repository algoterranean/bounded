import PaperIVSeries1083Arena

namespace ATG.PaperIVSeries1083
open ATG.PaperIVSeries1082.Word
noncomputable section
set_option maxHeartbeats 3000000

theorem arena_mul_result (k:Nat)(F:List Nat)(G:List Gate)(g:Nat)
 (hg:g<G.length)(hm:(G.getD g default).kind=.mul)
 (hx:(G.getD g default).x<F.length)(hy:(G.getD g default).y<F.length)
 (hz:(G.getD g default).z<F.length)
 (hs:value k (bitsAt F (G.getD g default).x)*value k (bitsAt F (G.getD g default).y)=
 value (2*k) (bitsAt F (G.getD g default).z)):
 let B:=gateBase k F.length g
 value (2*k) (readRow (2*k) (B+k) (arena k F G)) =
 value (2*k) (readRow (2*k) (G.getD g default).z (arena k F G)):=by
 let B:=gateBase k F.length g
 have hv:=mul_rows_sound k (G.getD g default).x (G.getD g default).y B (B+k+1) (B+2*k+1)
   (arena k F G) (arena_mul_valid _ _ _ _ hg hm hx hy)
 change value (2*k) (readRow (2*k) (B+k) (arena k F G))=_
 rw [hv,value_congr (g:=bitsAt F (G.getD g default).x) (fun j hj=>field_read _ _ _ _ _ hx (by omega)),
   value_congr (g:=bitsAt F (G.getD g default).y) (fun j hj=>field_read _ _ _ _ _ hy (by omega)),
   value_congr (g:=bitsAt F (G.getD g default).z) (fun j hj=>field_read _ _ _ _ _ hz hj.le)]
 exact hs

theorem arena_div_product (k:Nat)(F:List Nat)(G:List Gate)(g:Nat)
 (hg:g<G.length)(hm:(G.getD g default).kind=.divmod):
 let B:=gateBase k F.length g
 value (2*k) (readRow (2*k) B (arena k F G))=
 value k (bitsAt F (G.getD g default).z)*value k (bitsAt F (G.getD g default).y):=by
 let B:=gateBase k F.length g
 let p:=value k (bitsAt F (G.getD g default).z)*value k (bitsAt F (G.getD g default).y)
 change value (2*k) (readRow (2*k) B (arena k F G))=p
 have hp (j:Nat)(hj:j≤2*k):readRow (2*k) B (arena k F G) j=p.testBit j:=by
   rw [show B=B+0 by omega,gate_read _ _ _ _ _ _ hg (by unfold gateRows;omega) hj]
   unfold localRow;rw [hm];rfl
 rw [value_congr (g:=fun j=>p.testBit j) (fun j hj=>hp j hj.le)]
 exact value_word _ _ (mul_prefix_bound _ _ _ _ le_rfl)

theorem arena_div_add_valid (k:Nat)(F:List Nat)(G:List Gate)(g:Nat)
 (hg:g<G.length)(hm:(G.getD g default).kind=.divmod)
 (hx:(G.getD g default).x<F.length)(hr:(G.getD g default).remainder<F.length)
 (hs:value k (bitsAt F (G.getD g default).z)*value k (bitsAt F (G.getD g default).y)+
 value (2*k) (bitsAt F (G.getD g default).remainder)=value (2*k) (bitsAt F (G.getD g default).x)):
 let B:=gateBase k F.length g
 readRow (2*k) (B+3*k+2) (arena k F G) 0=false ∧
 readRow (2*k) (B+3*k+2) (arena k F G) (2*k)=false ∧
 AddLocal (2*k) (readRow (2*k) B (arena k F G))
    (readRow (2*k) (G.getD g default).remainder (arena k F G))
    (readRow (2*k) (G.getD g default).x (arena k F G))
    (readRow (2*k) (B+3*k+2) (arena k F G)):=by
 let B:=gateBase k F.length g
 let p:=fun j=>(value k (bitsAt F (G.getD g default).z)*value k (bitsAt F (G.getD g default).y)).testBit j
 let r:=bitsAt F (G.getD g default).remainder
 let x:=bitsAt F (G.getD g default).x
 have hp (j:Nat)(hj:j≤2*k):readRow (2*k) B (arena k F G) j=p j:=by
   rw [show B=B+0 by omega,gate_read _ _ _ _ _ _ hg (by unfold gateRows;omega) hj]
   unfold localRow;rw [hm];rfl
 have hc (j:Nat)(hj:j≤2*k):readRow (2*k) (B+3*k+2) (arena k F G) j=carry p r j:=by
   rw [show B+3*k+2=B+(3*k+2) by omega,gate_read _ _ _ _ _ _ hg (by unfold gateRows;omega) hj]
   unfold localRow;rw [hm]
   simp only [if_neg (show 3*k+2≠0 by omega),lt_self_iff_false,if_false];rfl
 have hv:value (2*k) p=value k (bitsAt F (G.getD g default).z)*value k (bitsAt F (G.getD g default).y):=
   value_word _ _ (mul_prefix_bound _ _ _ _ le_rfl)
 have hsum:value (2*k) p+value (2*k) r=value (2*k) x:=hv ▸ hs
 have hbound:value (2*k) p+value (2*k) r<2^(2*k):=hsum ▸ value_bound _ _
 obtain ⟨he,hv'⟩:=add_noncoverflow _ _ _ hbound
 have hbits :=(value_bits_injective (2*k) (sumBits p r) x).mp (hv'.trans hsum)
 change readRow (2*k) (B+3*k+2) (arena k F G) 0=false ∧
    readRow (2*k) (B+3*k+2) (arena k F G) (2*k)=false ∧ _
 refine ⟨(hc _ (by omega)).trans rfl,(hc _ le_rfl).trans he,?_⟩
 intro j hj
 rw [field_read _ _ _ _ _ hx hj.le,field_read _ _ _ _ _ hr hj.le,
   hp _ hj.le,hc _ hj.le,hc _ (by omega)]
 exact ⟨(hbits j hj).symm,rfl⟩

#print axioms arena_mul_result
#print axioms arena_div_product
#print axioms arena_div_add_valid
end
end ATG.PaperIVSeries1083
