import PaperIPumpingFieldMerge1076

/-! Exact one-hot physical shape for the newly merged parse table. The
old label/tag bounds are obtained from the actual supplied old parse
checker. No assumption of arbitrary label values in the larger cap. -/
namespace ATG.PaperIPumpingFieldMerge1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModEntail ATGPaperIIICNBarePow
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingSpan1073 ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
open ATG.PaperIPumpingCopyOrigin1075
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem cap_one (q n N:M.Num):M.le M.one (capM M q n N):=by
  exact one_le_positive A HV ss _ ⟨A.B9 _,Ne.symm (A.B1 _)⟩

theorem label_bound_new (q n h n' N':M.Num)(P F T B:M.Str)
    (HC:Check M q n h P F T B)(r:M.Num)(hr:strict M r h):
    ∃ a,M.le a (capM M q n' N') ∧ Field M (capM M q n h) P r 0 a:=by
  obtain ⟨a,ha,hLabel⟩:=label_exists A HV ss HC hr
  exact ⟨a,le_trans A HV ss _ _ _ ha.1 (span_bounds M HV ss q n' N').2.1,hLabel⟩

theorem branch_bound_new (q n h n' N':M.Num)(P F T B:M.Str)
    (HC:Check M q n h P F T B)(r:M.Num)(hr:strict M r h):
    ∃ b,M.le b (capM M q n' N') ∧ Field M (capM M q n h) P r 6 b ∧ (b=M.zero∨b=M.one):=by
  rcases HC.2.2.1.2 r hr with hz|ho
  · exact ⟨M.zero,A.B9 _,⟨A.B9 _,hz⟩,Or.inl rfl⟩
  · exact ⟨M.one,cap_one A HV ss _ _ _,⟨cap_one A HV ss _ _ _,ho⟩,Or.inr rfl⟩

theorem copied_oneField {h:M.Num}(D:Masks M h)(k q n n':M.Num)(O P S L Y F T B:M.Str)
    (HC:Check M q n h P F T B)(hO:OriginTable M D k O)
    (hY:MergeTable M h k (copySize M D.out.total D.ctx.total D.inn.total k)
      (capM M q n' (copySize M D.out.total D.ctx.total D.inn.total k)) (capM M q n h) O P S L Y)
    (f:Nat)(hf:f=0∨f=6):
    OneField M (copySize M D.out.total D.ctx.total D.inn.total k)
      (capM M q n' (copySize M D.out.total D.ctx.total D.inn.total k)) Y f:=by
  let N':=copySize M D.out.total D.ctx.total D.inn.total k
  let C':=capM M q n' N'
  let C:=capM M q n h
  intro t ht
  obtain ⟨tag,j,r,ho,hr⟩:=origin_bit_exists A HV ss D k t O hO ht
  have hwit:∃ v,M.le v C'∧Field M C P r f v:=by
    rcases hf with rfl|rfl
    · exact label_bound_new A HV ss q n h n' N' P F T B HC r hr
    · obtain ⟨v,hv,hf,_⟩:=branch_bound_new A HV ss q n h n' N' P F T B HC r hr
      exact ⟨v,hv,hf⟩
  obtain ⟨v,hv,hV⟩:=hwit
  refine ⟨v,hv,?_⟩
  intro x hx
  rw [merge_copied A HV ss D k N' C' C t tag j r x O P S L Y f hf hO ho ht hx hY]
  constructor
  · intro hX
    exact field_unique' A HV ss HC hr f (by rcases hf with rfl|rfl <;> decide) hX hV
  · intro he
    subst x
    exact hV

theorem merged_branch {h:M.Num}(D:Masks M h)(k q n n':M.Num)(O P S L Y F T B:M.Str)
    (HC:Check M q n h P F T B)(hO:OriginTable M D k O)
    (hY:MergeTable M h k (copySize M D.out.total D.ctx.total D.inn.total k)
      (capM M q n' (copySize M D.out.total D.ctx.total D.inn.total k)) (capM M q n h) O P S L Y):
    ∀ t,strict M t (copySize M D.out.total D.ctx.total D.inn.total k)→
      pbit M Y t 6 M.zero∨pbit M Y t 6 M.one:=by
  let N':=copySize M D.out.total D.ctx.total D.inn.total k
  let C':=capM M q n' N'
  let C:=capM M q n h
  intro t ht
  obtain ⟨tag,j,r,ho,hr⟩:=origin_bit_exists A HV ss D k t O hO ht
  rcases HC.2.2.1.2 r hr with hz|ho'
  · exact Or.inl ((merge_copied A HV ss D k N' C' C t tag j r _ O P S L Y 6 (Or.inr rfl) hO ho ht (A.B9 _) hY).mpr ⟨A.B9 _,hz⟩)
  · exact Or.inr ((merge_copied A HV ss D k N' C' C t tag j r _ O P S L Y 6 (Or.inr rfl) hO ho ht (cap_one A HV ss _ _ _) hY).mpr ⟨cap_one A HV ss _ _ _,ho'⟩)

theorem span_oneField (h k N C C0:M.Num)(O P S L Y:M.Str)
    (hS:SpanFields M N C S)(hY:MergeTable M h k N C C0 O P S L Y)
    (f:Nat)(hf:f=1∨f=2):OneField M N C Y f:=by
  have hfS:OneField M N C S f:=by rcases hf with rfl|rfl;exact hS.1;exact hS.2
  intro t ht
  obtain ⟨v,hv,hxS⟩:=hfS t ht
  exact ⟨v,hv,fun x hx=>(merge_span A HV ss h k N C C0 t x O P S L Y f hf ht hx hY).trans (hxS x hx)⟩

theorem link_oneField (h k N C C0:M.Num)(O P S L Y:M.Str)
    (hL:LinkFields M N C L)(hY:MergeTable M h k N C C0 O P S L Y)
    (f:Nat)(hf:f=3∨f=4∨f=5):OneField M N C Y f:=by
  have hfL:OneField M N C L f:=by rcases hf with rfl|rfl|rfl;exact hL.1;exact hL.2.1;exact hL.2.2
  intro t ht
  obtain ⟨v,hv,hx⟩:=hfL t ht
  exact ⟨v,hv,fun x hxc=>(merge_link A HV ss h k N C C0 t x O P S L Y f hf ht hxc hY).trans (hx x hxc)⟩

theorem merged_shape {h:M.Num}(D:Masks M h)(k q n n':M.Num)(O P S L Y F T B:M.Str)
    (HC:Check M q n h P F T B)(hO:OriginTable M D k O)
    (hS:SpanFields M (copySize M D.out.total D.ctx.total D.inn.total k)
      (capM M q n' (copySize M D.out.total D.ctx.total D.inn.total k)) S)
    (hL:LinkFields M (copySize M D.out.total D.ctx.total D.inn.total k)
      (capM M q n' (copySize M D.out.total D.ctx.total D.inn.total k)) L)
    (hY:MergeTable M h k (copySize M D.out.total D.ctx.total D.inn.total k)
      (capM M q n' (copySize M D.out.total D.ctx.total D.inn.total k)) (capM M q n h) O P S L Y):
    Shape M q n' (copySize M D.out.total D.ctx.total D.inn.total k) Y:=by
  let N':=copySize M D.out.total D.ctx.total D.inn.total k
  let C':=capM M q n' N'
  let C:=capM M q n h
  refine ⟨?_,merged_branch A HV ss D k q n n' O P S L Y F T B HC hO hY⟩
  intro t ht f hf
  obtain ⟨i,hi,rfl⟩:=numeral_exhaust A f 6 hf
  have hif:OneField M N' C' Y i:=by
    have hcases:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6:=by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact copied_oneField A HV ss D k q n n' O P S L Y F T B HC hO hY 0 (Or.inl rfl)
    · exact span_oneField A HV ss h k N' C' C O P S L Y hS hY 1 (Or.inl rfl)
    · exact span_oneField A HV ss h k N' C' C O P S L Y hS hY 2 (Or.inr rfl)
    · exact link_oneField A HV ss h k N' C' C O P S L Y hL hY 3 (Or.inl rfl)
    · exact link_oneField A HV ss h k N' C' C O P S L Y hL hY 4 (Or.inr (Or.inl rfl))
    · exact link_oneField A HV ss h k N' C' C O P S L Y hL hY 5 (Or.inr (Or.inr rfl))
    · exact copied_oneField A HV ss D k q n n' O P S L Y F T B HC hO hY 6 (Or.inr rfl)
  exact hif t ht

#print axioms cap_one
#print axioms label_bound_new
#print axioms branch_bound_new
#print axioms copied_oneField
#print axioms merged_branch
#print axioms span_oneField
#print axioms link_oneField
#print axioms merged_shape
end
end ATG.PaperIPumpingFieldMerge1076
