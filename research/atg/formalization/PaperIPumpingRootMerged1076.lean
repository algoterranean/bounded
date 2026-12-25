import PaperIPumpingRootCases1076
import PaperIPumpingRootPlacement1076
import PaperIPumpingMergeSpanSemantics1076

namespace ATG.PaperIPumpingRootMerged1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingSpan1073
open ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075 ATG.PaperIPumpingCopyOrigin1075
open ATG.PaperIPumpingCopyLinks1076 ATG.PaperIPumpingFieldMerge1076 ATG.PaperIPumpingRootLabel1076
open ATG.PaperIPumpingRootCases1076 ATG.PaperIPumpingRootPlacement1076 ATG.PaperIPumpingDecomposition1076
open ATG.PaperIPumpingInterval1076 ATG.PaperIPumpingLiteral1072
noncomputable section
variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss

theorem actual_merged_root {q n h:M.Num}{P X T B:M.Str}(HC:Check M q n h P X T B)
    (D:Masks M h)(k p a b u v x y z common:M.Num)(O S L:M.Str)
    (HD:Decomposition M q n h p common a b u v x y z P)
    (hO:OriginTable M D k O)
    (hCases:(a≠M.zero∧M.bit (originIdx M M.zero M.zero M.zero M.zero) O)∨
      (a=M.zero∧k≠M.zero∧M.bit (originIdx M M.zero M.one M.zero a) O)∨
      (a=M.zero∧k=M.zero∧M.bit (originIdx M M.zero (nv M 2) M.zero b) O))
    (hLabel:mfield M h k (capM M q n h) O P S L M.zero 0 M.zero)
    (hS:ActualSpanTable M k u v x y z (capM M q n h) h
      (copySize M D.out.total D.ctx.total D.inn.total k) P O S)
    (hL:ActualLinkTable M (copySize M D.out.total D.ctx.total D.inn.total k) h k a b
      (capM M q (RepLength M k u v x y z) (copySize M D.out.total D.ctx.total D.inn.total k)) P O L):
    MergeRoot M h k (capM M q n h) (RepLength M k u v x y z) O P S L :=by
  let N:=copySize M D.out.total D.ctx.total D.inn.total k
  let C:=capM M q n h
  let m:=RepLength M k u v x y z
  obtain ⟨ha,hb,hab,hLA,hLB,hA,hB,hFactor,hPos⟩:=HD
  have rootSpan:Span M C P M.zero M.zero n:=
    ⟨⟨F.B9 _,HC.2.2.2.1.2.1⟩,⟨(span_bounds M HV ss q n h).1,HC.2.2.2.1.2.2.1⟩⟩
  have helper (tag j r lo hi:M.Num)(hOrg:M.bit (originIdx M M.zero tag j r) O)
      (hOld:Span M C P r lo hi)(hPl:Placement M k u v x y z tag j lo hi M.zero m):
      MergeRoot M h k C m O P S L:=by
    have ht:strict M M.zero N := ((hO _ _ _ _).mp hOrg).1
    obtain ⟨h1,h2⟩:=span_field_exact F HV ss HC D k u v x y z N M.zero tag j r lo hi M.zero m O S hPos hO hS ht hOrg hOld hPl
    refine ⟨hLabel,(mfield_span F HV ss h k C M.zero M.zero O P S L 1 (Or.inl rfl)).mpr ((h1 _).mpr rfl),
      (mfield_span F HV ss h k C M.zero m O P S L 2 (Or.inr rfl)).mpr ((h2 _).mpr rfl),?_⟩
    exact (merged_link_sem F HV ss N h k a b _ C M.zero M.zero P O S L 3 (Or.inl rfl) ht (F.B9 _) hL).mpr
      (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
  rcases hCases with ⟨_,hO'⟩|hCases
  · exact helper M.zero M.zero M.zero M.zero n hO' rootSpan (outside_root_placement F HV ss n p k u v x y z hFactor)
  · have ha0:a=M.zero:=hCases.elim And.left And.left
    have hu:u=M.zero:=field_unique' F HV ss HC ha 1 (by decide) hA.1 (ha0.symm ▸ rootSpan.1)
    have he:M.add (M.add (M.add u v) x) y=n:=field_unique' F HV ss HC ha 2 (by decide) hA.2 (ha0.symm ▸ rootSpan.2)
    have hz:z=M.zero:=add_cancel_left F HV ss n z M.zero (by have hf:=hFactor.1; rw [he] at hf; exact hf.trans ((F.B3 _).symm))
    subst u;subst z
    simp only [zero_add F HV ss] at hA hB
    rcases hCases with ⟨ha0,hk,hOrg⟩|⟨ha0,hk,hOrg⟩
    · exact helper M.one M.zero a M.zero (M.add (M.add v x) y) hOrg hA
        (context_root_placement F HV ss k v x y ⟨F.B9 _,Ne.symm hk⟩)
    · subst k
      exact helper (nv M 2) M.zero b v (M.add v x) hOrg hB (inner_root_zero_placement F HV ss v x y)

#print axioms actual_merged_root
end
end ATG.PaperIPumpingRootMerged1076
