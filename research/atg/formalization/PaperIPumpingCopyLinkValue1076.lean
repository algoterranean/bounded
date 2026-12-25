import PaperIPumpingCopyParentUnique1076

namespace ATG.PaperIPumpingCopyLinks1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNBarePow ATG.PaperIPumpingModelParse1073
open ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingCopyDense1075 ATG.PaperIPumpingPartition1075
noncomputable section
set_option maxHeartbeats 1500000

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem link_value_unique {h q n:M.Num}{P F T B Q:M.Str}(HC:Check M q n h P F T B)
    (D:Masks M h)(k a b lo hi lo' hi':M.Num)
    (ha:strict M a h)(hb:strict M b h)
    (hA:Span M (capM M q n h) P a lo hi)(hB:Span M (capM M q n h) P b lo' hi')
    (hCtx:∀ r,active D.ctx r→Inside M (capM M q n h) P lo hi r)
    (hInn:∀ r,active D.inn r→Inside M (capM M q n h) P lo' hi' r)
    (t f v w:M.Num)(hQ:OriginExact D k Q)
    (hV:LinkSem M h k a b P Q t f v)(hW:LinkSem M h k a b P Q t f w):v=w:=by
  have h34:=nv_ne A 3 4 (by decide)
  have h35:=nv_ne A 3 5 (by decide)
  rcases hV with ⟨hf,hV⟩|⟨hf,hV⟩ <;>rcases hW with ⟨hg,hW⟩|⟨hg,hW⟩
  · rcases hV with ⟨ht,hv⟩|⟨ht,hv⟩ <;>rcases hW with ⟨ht',hw⟩|⟨ht',hw⟩
    · exact hv.trans hw.symm
    · exact False.elim (ht' ht)
    · exact False.elim (ht ht')
    · rcases hv with hv|hv <;>rcases hw with hw|hw
      all_goals
        apply new_edge_parent_unique A HV ss HC D k a b lo hi lo' hi' ha hb hA hB hCtx hInn v w _ _ t hQ _ _ hv hw
      all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · rcases hg with he|he
    · exact False.elim (h34 (hf.symm.trans he))
    · exact False.elim (h35 (hf.symm.trans he))
  · rcases hf with he|he
    · exact False.elim (h34 (hg.symm.trans he))
    · exact False.elim (h35 (hg.symm.trans he))
  · rcases hV with ⟨hv,hL⟩|hE <;>rcases hW with ⟨hw,hL'⟩|hE'
    · exact hv.trans hw.symm
    · exact False.elim (leaf_no_edge A HV ss HC D k a b t f w hQ hL hE')
    · exact False.elim (leaf_no_edge A HV ss HC D k a b t f v hQ hL' hE)
    · exact new_edge_unique A HV ss HC D k a b t f v w hQ hf hE hE'

#print axioms link_value_unique
end
end ATG.PaperIPumpingCopyLinks1076
