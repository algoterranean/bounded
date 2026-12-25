import PaperIVSeries1084GateComplete
import PaperIVSeries1083ArenaBounds

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula
open ATG.PaperIVSeries1082.Word ATG.PaperIVSeries1083
open ATG.PaperIVSeries1083.Gate
set_option maxHeartbeats 2500000
set_option linter.unnecessarySimpa false

theorem arena_add_eval (n:NEnv listModel)(S:SEnv listModel)(k x y z aux:E)(d K g:Nat)
 (F:List Nat)(G:List Gate)
 (hg:g<G.length)(hm:(G.getD g default).kind=.add)
 (hk:ev n S k d=K)(hS:S 0=arena K F G)
 (hx:ev n S x d=(G.getD g default).x)(hy:ev n S y d=(G.getD g default).y)
 (hz:ev n S z d=(G.getD g default).z)(ha:ev n S aux d=gateBase K F.length g)
 (hX:(G.getD g default).x<F.length)(hY:(G.getD g default).y<F.length)
 (hZ:(G.getD g default).z<F.length)
 (hb:∀ a∈F,a<2^K)
 (hs:F.getD (G.getD g default).x 0+F.getD (G.getD g default).y 0=F.getD (G.getD g default).z 0):
 Eval listModel n S (opAdd k x y z aux d):=by
 apply (eval_opAdd _ _ _ _ _ _ _ _).mpr
 rw [hk,hS,hx,hy,hz,ha]
 apply arena_add_valid _ _ _ _ hg hm hX hY hZ
 have h (r:Nat)(hr:r<F.length):value (2*K) (bitsAt F r)=F.getD r 0:=by
   apply value_word
   have hmem:F.getD r 0∈F:=by simpa [List.getD,List.getElem?_eq_getElem,hr] using List.getElem_mem hr
   exact (hb _ hmem).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
 rw [h _ hX,h _ hY,h _ hZ];exact hs

theorem arena_mul_eval (n:NEnv listModel)(S:SEnv listModel)(k x y z aux:E)(d K g:Nat)
 (F:List Nat)(G:List Gate)
 (hg:g<G.length)(hm:(G.getD g default).kind=.mul)
 (hk:ev n S k d=K)(hS:S 0=arena K F G)
 (hx:ev n S x d=(G.getD g default).x)(hy:ev n S y d=(G.getD g default).y)
 (hz:ev n S z d=(G.getD g default).z)(ha:ev n S aux d=gateBase K F.length g)
 (hX:(G.getD g default).x<F.length)(hY:(G.getD g default).y<F.length)
 (hZ:(G.getD g default).z<F.length)
 (hb:∀ a∈F,a<2^K)
 (hs:F.getD (G.getD g default).z 0=F.getD (G.getD g default).x 0*F.getD (G.getD g default).y 0):
 Eval listModel n S (opMul k x y z aux d):=by
 apply (eval_mul_local _ _ _ _ _ _ _ _).mpr
 rw [hk,hS,hx,hy,hz,ha]
 refine ⟨arena_mul_valid _ _ _ _ hg hm hX hY,?_⟩
 apply Eq.symm
 apply arena_mul_result _ _ _ _ hg hm hX hY hZ
 have h (r:Nat)(hr:r<F.length):F.getD r 0<2^K:=by
   apply hb
   simpa [List.getD,List.getElem?_eq_getElem,hr] using List.getElem_mem hr
 rw [show value K (bitsAt F (G.getD g default).x)=F.getD (G.getD g default).x 0 from value_word _ _ (h _ hX),
   show value K (bitsAt F (G.getD g default).y)=F.getD (G.getD g default).y 0 from value_word _ _ (h _ hY),
   show value (2*K) (bitsAt F (G.getD g default).z)=F.getD (G.getD g default).z 0 from value_word _ _
     ((h _ hZ).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
 exact hs.symm

theorem arena_div_eval (n:NEnv listModel)(S:SEnv listModel)(k x y q r aux:E)(d K g:Nat)
 (F:List Nat)(G:List Gate)
 (hg:g<G.length)(hm:(G.getD g default).kind=.divmod)
 (hk:ev n S k d=K)(hS:S 0=arena K F G)
 (hx:ev n S x d=(G.getD g default).x)(hy:ev n S y d=(G.getD g default).y)
 (hq:ev n S q d=(G.getD g default).z)(hr:ev n S r d=(G.getD g default).remainder)
 (ha:ev n S aux d=gateBase K F.length g)
 (hX:(G.getD g default).x<F.length)(hY:(G.getD g default).y<F.length)
 (hQ:(G.getD g default).z<F.length)(hR:(G.getD g default).remainder<F.length)
 (hb:∀ a∈F,a<2^K)
 (hs:F.getD (G.getD g default).x 0=
   F.getD (G.getD g default).z 0*F.getD (G.getD g default).y 0+F.getD (G.getD g default).remainder 0)
 (hl:F.getD (G.getD g default).remainder 0<F.getD (G.getD g default).y 0):
 Eval listModel n S (opDivMod k x y q r aux d):=by
 have h (a:Nat)(ha:a<F.length):F.getD a 0<2^K:=by
   apply hb
   simpa [List.getD,List.getElem?_eq_getElem,ha] using List.getElem_mem ha
 apply eval_div_local
 · rw [hk,hS,hq,hy,ha]
   exact arena_div_mul_valid _ _ _ _ hg hm hQ hY
 · rw [hk,hS,ha]
   exact (arena_div_result _ _ _ _ hg hm hQ hY).symm
 · rw [hk,hS,hx,hr,ha]
   apply arena_div_add_valid _ _ _ _ hg hm hX hR
   rw [show value K (bitsAt F (G.getD g default).z)=F.getD (G.getD g default).z 0 from value_word _ _ (h _ hQ),
     show value K (bitsAt F (G.getD g default).y)=F.getD (G.getD g default).y 0 from value_word _ _ (h _ hY),
     show value (2*K) (bitsAt F (G.getD g default).remainder)=F.getD (G.getD g default).remainder 0 from value_word _ _
       ((h _ hR).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
     show value (2*K) (bitsAt F (G.getD g default).x)=F.getD (G.getD g default).x 0 from value_word _ _
       ((h _ hX).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
   exact hs.symm
 · rw [hk,hS,hr,hy]
   unfold val
   rw [field_value _ _ _ _ hR ((h _ hR).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
       field_value _ _ _ _ hY ((h _ hY).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
   exact hl

#print axioms arena_add_eval
#print axioms arena_mul_eval
#print axioms arena_div_eval
end ATG.PaperIVSeries1084
