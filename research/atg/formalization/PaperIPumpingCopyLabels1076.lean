import PaperIPumpingCopyLinkOrder1076
import PaperIPumpingMergeRows1076
import PaperIPumpingDecomposition1076

/-! Exact label transport through the genuine rerouted child indices.
    Every substituted boundary node has the same grammar variable, and
    the clause claims only the physical merged label bit. -/
namespace ATG.PaperIPumpingCopyLabels1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075 ATG.PaperIPumpingCopyOrigin1075
open ATG.PaperIPumpingCopyLinks1076 ATG.PaperIPumpingFieldMerge1076
open ATG.PaperIPumpingCopyOrder1076 ATG.PaperIPumpingDecomposition1076
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

theorem routed_label_cases (M:Model)(k a b tag j d tag' j' r':M.Num)
    (HR:Routed M k a b tag j d tag' j' r'):
    r'=d∨(d=a∧r'=b)∨(d=b∧r'=a) := by
  unfold Routed at HR
  grind

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem routed_preserves_label {q n h:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (k a b tag j d tag' j' r' ell common:M.Num)
    (ha:strict M a h)(hb:strict M b h)
    (hA:Label M (capM M q n h) P a common)(hB:Label M (capM M q n h) P b common)
    (hD:Label M (capM M q n h) P d ell)(HR:Routed M k a b tag j d tag' j' r'):
    Label M (capM M q n h) P r' ell := by
  rcases routed_label_cases M k a b tag j d tag' j' r' HR with he|⟨hd,hr⟩|⟨hd,hr⟩
  · exact he.symm ▸ hD
  · subst d; subst r'
    have he:=field_unique' A HV ss HC ha 0 (by decide) hD hA
    exact he.symm ▸ hB
  · subst d; subst r'
    have he:=field_unique' A HV ss HC hb 0 (by decide) hD hB
    exact he.symm ▸ hA

theorem copied_label_mfield {h:M.Num}(D:Masks M h)(k C t tag j r ell:M.Num)
    (O P S L:M.Str)(hO:OriginTable M D k O)(hOrigin:M.bit (originIdx M t tag j r) O)
    (hL:Label M C P r ell):mfield M h k C O P S L t 0 ell := by
  unfold mfield Merged
  left
  exact ⟨Or.inl rfl,(copied_exact A HV ss D k C t (nv M 0) ell tag j r O P hO hOrigin).mpr hL⟩

theorem edge_preserves_label {q n h:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (D:Masks M h)(k a b t f v ell common:M.Num)(O S L:M.Str)
    (ha:strict M a h)(hb:strict M b h)
    (hA:Label M (capM M q n h) P a common)(hB:Label M (capM M q n h) P b common)
    (hO:OriginTable M D k O)
    (hE:NewEdge M h k a b P O t f v)
    (hLabel:∀ tag j r d,M.bit (originIdx M t tag j r) O →
      strict M d h → M.bit (idxM M r f d) P → Label M (capM M q n h) P d ell):
    mfield M h k (capM M q n h) O P S L v 0 ell := by
  obtain ⟨tag,htag,j,hj,r,hr,tag',htag',j',hj',r',hr',d,hd,hOrig,hOrig',hd',hB',hF,hRoute⟩:=hE
  have hL:=routed_preserves_label A HV ss HC k a b tag j d tag' j' r' ell common ha hb hA hB
    (hLabel tag j r d hOrig hd' hF) hRoute
  exact copied_label_mfield A HV ss D k _ v tag' j' r' ell O P S L hO hOrig' hL

#print axioms routed_label_cases
#print axioms routed_preserves_label
#print axioms copied_label_mfield
#print axioms edge_preserves_label
end
end ATG.PaperIPumpingCopyLabels1076
