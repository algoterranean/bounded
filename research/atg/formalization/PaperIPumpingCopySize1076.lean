import PaperIPumpingCopyMasks1076
import PaperIPumpingDecomposition1076
namespace ATG.PaperIPumpingCardinal1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
open ATG.PaperIPumpingPartition1075 ATG.PaperIPumpingCopyDense1075 ATG.PaperIPumpingCopyRank1075
open ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLiteral1072
open ATGPaperIIICNBarePow ATG.PaperIPumpingDecomposition1076 PaperI.DenseRank1075
noncomputable section
set_option maxHeartbeats 3000000
variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss

theorem copy_count_algebra (n o c i k u v x y z:M.Num)
    (hn:M.add (M.add (M.add (M.add u v) x) y) z=n)
    (hN:suc M n=suc M n) -- makes ordinary arithmetic environment explicit
    (hOld:suc M (M.add (M.add o c) i)=M.mul (nv M 2) n)
    (hOuter:suc M (M.add c i)=M.add (M.add (M.add v x) y) (M.add (M.add v x) y))
    (hInner:suc M i=M.add x x):
    suc M (copySize M o c i k)=M.mul (nv M 2) (RepLength M k u v x y z):=by
  letI : Std.Associative M.add := ⟨add_assoc F HV ss⟩
  letI : Std.Commutative M.add := ⟨add_comm F HV ss⟩
  have hC:c=M.add (M.add v y) (M.add v y):=by
    rw [←F.B4,hInner] at hOuter
    apply add_cancel_right F HV ss _ _ (M.add x x)
    rw [hOuter]
    ac_rfl
  have hO:o=M.add (M.add u z) (M.add u z):=by
    rw [←F.B4,hInner,hC,two_mul F HV ss,←hn] at hOld
    apply add_cancel_right F HV ss _ _ (M.add (M.add (M.add v y) (M.add v y)) (M.add x x))
    rw [←add_assoc F HV ss,hOld]
    ac_rfl
  unfold copySize RepLength
  rw [←F.B4,hInner,hC,hO,two_mul F HV ss]
  -- Expand the doubled context contribution and reorder the addends.
  simp only [mul_add F HV ss]
  ac_rfl

variable {q n N:M.Num}{P W T B:M.Str}(HC:Check M q n N P W T B)
include HC

theorem actual_copy_count (R:RUN M)(PH:PHP M)(D:Masks M N)(k p a rt rt' u v x y z:M.Num)
    (h:Decomposition M q n N p a rt rt' u v x y z P)
    (hOut:∀ r,strict M r N→(M.bit r D.out.X↔Outside M (capM M q n N) P u (M.add (M.add (M.add u v) x) y) r))
    (hCtx:∀ r,strict M r N→(M.bit r D.ctx.X↔Middle M (capM M q n N) P u (M.add (M.add (M.add u v) x) y) (M.add u v) (M.add (M.add u v) x) r))
    (hInn:∀ r,strict M r N→(M.bit r D.inn.X↔Inside M (capM M q n N) P (M.add u v) (M.add (M.add u v) x) r)):
    suc M (copySize M D.out.total D.ctx.total D.inn.total k)=M.mul (nv M 2) (RepLength M k u v x y z):=by
  obtain ⟨hrt,hrt',_,_,_,hOS,hIS,hFac,_⟩:=h
  let C:=capM M q n N
  let hi:=M.add (M.add (M.add u v) x) y
  let lo':=M.add u v
  let hi':=M.add (M.add u v) x
  have hlo:M.le u lo':=F.B8 _ _
  have hhi:M.le hi' hi:=F.B8 _ _
  have hPart (r:M.Num)(hr:strict M r N):
      (M.bit r D.out.X∧¬M.bit r D.ctx.X∧¬M.bit r D.inn.X)∨
      (¬M.bit r D.out.X∧M.bit r D.ctx.X∧¬M.bit r D.inn.X)∨
      (¬M.bit r D.out.X∧¬M.bit r D.ctx.X∧M.bit r D.inn.X):=by
    rw [hOut _ hr,hCtx _ hr,hInn _ hr]
    obtain ⟨he,h1,h2,h3⟩:=partition_exact F HV ss u hi lo' hi' r C P hlo hhi
    rcases he with he|he|he
    · exact Or.inl ⟨he,fun h=>h1 ⟨he,h⟩,fun h=>h2 ⟨he,h⟩⟩
    · exact Or.inr (Or.inl ⟨fun h=>h1 ⟨h,he⟩,he,fun h=>h3 ⟨he,h⟩⟩)
    · exact Or.inr (Or.inr ⟨fun h=>h2 ⟨h,he⟩,fun h=>h3 ⟨h,he⟩,he⟩)
  have hTotal:=partition_total_counts F HV ss D.out.count D.ctx.count D.inn.count hPart D.out.last D.ctx.last D.inn.last
  obtain ⟨A,hAL,hA⟩:=mask_create F HV ss C u hi N P
  obtain ⟨outer,he⟩:=make_mask F HV ss R N A hAL
  have hOuterMask:∀ r,strict M r N→(M.bit r outer.X↔Inside M C P u hi r):=by
    intro r hr;rw [he];exact hA r hr
  have hUnion (r:M.Num)(hr:strict M r N):
      (M.bit r D.ctx.X∧¬M.bit r D.inn.X∧M.bit r outer.X)∨
      (¬M.bit r D.ctx.X∧M.bit r D.inn.X∧M.bit r outer.X)∨
      (¬M.bit r D.ctx.X∧¬M.bit r D.inn.X∧¬M.bit r outer.X):=by
    rw [hCtx _ hr,hInn _ hr,hOuterMask _ hr]
    by_cases hIn:Inside M C P lo' hi' r
    · exact Or.inr (Or.inl ⟨fun h=>h.2 hIn,hIn,inside_nested F HV ss u hi lo' hi' r C P hlo hhi hIn⟩)
    · by_cases hO:Inside M C P u hi r
      · exact Or.inl ⟨⟨hO,hIn⟩,hIn,hO⟩
      · exact Or.inr (Or.inr ⟨fun h=>hO h.1,hIn,hO⟩)
  have hOuterTotal:=disjoint_union_prefix F HV ss D.ctx.count D.inn.count outer.count hUnion
    (le_refl F N) D.ctx.last D.inn.last outer.last
  have hdO:M.add u (M.add (M.add v x) y)=hi:=by
    unfold hi;rw [←add_assoc F HV ss,←add_assoc F HV ss]
  have hSizeO:=subtree_size F HV ss HC R PH hrt hOS hdO hOuterMask outer.count outer.last
  have hSizeI:=subtree_size F HV ss HC R PH hrt' hIS (rfl:M.add lo' x=hi') hInn D.inn.count D.inn.last
  rw [←hOuterTotal] at hSizeO
  have hOld:suc M (M.add (M.add D.out.total D.ctx.total) D.inn.total)=M.mul (nv M 2) n:=hTotal.symm ▸ HC.2.1
  exact copy_count_algebra F HV ss n D.out.total D.ctx.total D.inn.total k u v x y z hFac.1 rfl hOld hSizeO hSizeI

#print axioms copy_count_algebra
#print axioms actual_copy_count
end
end ATG.PaperIPumpingCardinal1076
