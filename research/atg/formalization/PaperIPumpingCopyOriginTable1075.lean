import PaperIPumpingCopyOrigin1075

namespace ATG.PaperIPumpingCopyOrigin1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIModEntail ATGPaperIIICNBarePow ATG.GuardedResourcePrograms
open ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
set_option maxHeartbeats 1800000
noncomputable section
variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem originIdx_injective (t tag j r t' tag' j' r':M.Num)
    (he:originIdx M t tag j r=originIdx M t' tag' j' r'):
    t=t'∧tag=tag'∧j=j'∧r=r' := by
  unfold originIdx at he
  obtain ⟨e1,er⟩:=pairM_injective A HV ss _ _ _ _ he
  obtain ⟨e2,ej⟩:=pairM_injective A HV ss _ _ _ _ e1
  obtain ⟨et,eTag⟩:=pairM_injective A HV ss _ _ _ _ e2
  exact ⟨et,eTag,ej,er⟩

theorem originIdx_mono (t tag j r t' tag' j' r':M.Num)
    (ht:M.le t t')(hTag:M.le tag tag')(hj:M.le j j')(hr:M.le r r'):
    M.le (originIdx M t tag j r) (originIdx M t' tag' j' r') := by
  unfold originIdx
  exact pairM_mono A HV ss _ _ _ _ (pairM_mono A HV ss _ _ _ _
    (pairM_mono A HV ss _ _ _ _ ht hTag) hj) hr

theorem actual_origin_table {h:M.Num}(D:Masks M h)(k:M.Num):
    ∃ P:M.Str,∀ t tag j r,M.bit (originIdx M t tag j r) P ↔
      strict M t (copySize M D.out.total D.ctx.total D.inn.total k) ∧
      M.le tag (nv M 2) ∧ M.le j k ∧ strict M r h ∧ Origin M D k t tag j r := by
  let N:=copySize M D.out.total D.ctx.total D.inn.total k
  let K:=originIdx M N (nv M 2) k h
  obtain ⟨P,hP,hsel⟩:=comprehension_of_satisfies M HV selector
    (nenv M h D.out.total D.ctx.total D.inn.total k) (senv M D) (suc M K)
  refine ⟨P,?_⟩
  intro t tag j r
  constructor
  · intro hb
    have hlt:=strict_le_trans A HV ss _ _ _ (A.L1 _ _ hb) hP
    obtain ⟨t',ht,tag',hTag,j',hj,r',hr,he,hOrg⟩:=
      (selector_exact A HV ss D k _).mp ((hsel _ hlt).mp hb)
    obtain ⟨rfl,rfl,rfl,rfl⟩:=originIdx_injective A HV ss _ _ _ _ _ _ _ _ he
    exact ⟨ht,hTag,hj,hr,hOrg⟩
  · rintro ⟨ht,hTag,hj,hr,hOrg⟩
    have hle : M.le (originIdx M t tag j r) K :=
      originIdx_mono A HV ss _ _ _ _ _ _ _ _ ht.1 hTag hj hr.1
    exact (hsel _ ((A.B11 _ _).mp hle)).mpr
      ((selector_exact A HV ss D k _).mpr ⟨t,ht,tag,hTag,j,hj,r,hr,rfl,hOrg⟩)

#print axioms originIdx_injective
#print axioms originIdx_mono
#print axioms actual_origin_table
end
end ATG.PaperIPumpingCopyOrigin1075
