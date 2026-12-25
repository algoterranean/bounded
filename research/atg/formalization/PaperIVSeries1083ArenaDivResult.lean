import PaperIVSeries1083ArenaArithmetic

namespace ATG.PaperIVSeries1083
open ATG.PaperIVSeries1082.Word
noncomputable section
theorem arena_div_result (k:Nat)(F:List Nat)(G:List Gate)(g:Nat)
 (hg:g<G.length)(hm:(G.getD g default).kind=.divmod)
 (hq:(G.getD g default).z<F.length)(hy:(G.getD g default).y<F.length):
 let B:=gateBase k F.length g
 value (2*k) (readRow (2*k) (B+1+k) (arena k F G)) =
 value (2*k) (readRow (2*k) B (arena k F G)):=by
 let B:=gateBase k F.length g
 have hv:=mul_rows_sound k (G.getD g default).z (G.getD g default).y (B+1) (B+1+k+1) (B+1+2*k+1)
   (arena k F G) (arena_div_mul_valid _ _ _ _ hg hm hq hy)
 change value (2*k) (readRow (2*k) (B+1+k) (arena k F G))=_
 rw [hv,value_congr (g:=bitsAt F (G.getD g default).z) (fun j hj=>field_read _ _ _ _ _ hq (by omega)),
   value_congr (g:=bitsAt F (G.getD g default).y) (fun j hj=>field_read _ _ _ _ _ hy (by omega))]
 exact (arena_div_product _ _ _ _ hg hm).symm
#print axioms arena_div_result
end
end ATG.PaperIVSeries1083
