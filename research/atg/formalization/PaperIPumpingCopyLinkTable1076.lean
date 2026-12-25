import PaperIPumpingCopyLinkSyntax1076

namespace ATG.PaperIPumpingCopyLinks1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNBarePow ATGPaperIIIModEntail ATG.GuardedResourcePrograms
open ATG.PaperIPumpingModelParse1073
noncomputable section
set_option maxHeartbeats 1300000

theorem link_table_create (M:Model)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
    (N h k a b C:M.Num)(P Q:M.Str):
    ∃ L:M.Str,M.le (M.length L) (suc M (idxM M N (nv M 5) C))∧
      ∀ t f v,M.bit (idxM M t f v) L↔
        strict M t N∧M.le f (nv M 5)∧M.le v C∧LinkSem M h k a b P Q t f v:=by
  let A:=basic_facts M HV ss
  let K:=idxM M N (nv M 5) C
  obtain ⟨L,hL,hS⟩:=comprehension_of_satisfies M HV linkSelector
    (linkEnv M N h k a b C) (pairEnv P Q) (suc M K)
  refine ⟨L,hL,?_⟩
  intro t f v
  constructor
  · intro hb
    have hlt:=strict_le_trans A HV ss _ _ _ (A.L1 _ _ hb) hL
    obtain ⟨t',ht,f',hf,v',hv,ht',he,hsem⟩:=
      (selector_exact M HV N h k a b C _ P Q).mp ((hS _ hlt).mp hb)
    obtain ⟨he1,he2⟩:=pairM_injective A HV ss _ _ _ _ he
    obtain ⟨he3,he4⟩:=pairM_injective A HV ss _ _ _ _ he1
    subst t';subst f';subst v'
    exact ⟨ht',hf,hv,hsem⟩
  · rintro ⟨ht,hf,hv,hsem⟩
    have hle:M.le (idxM M t f v) K:=
      pairM_mono A HV ss _ _ _ _ (pairM_mono A HV ss _ _ _ _ ht.1 hf) hv
    exact (hS _ ((A.B11 _ _).mp hle)).mpr
      ((selector_exact M HV N h k a b C _ P Q).mpr ⟨t,ht.1,f,hf,v,hv,ht,rfl,hsem⟩)

#print axioms link_table_create
end
end ATG.PaperIPumpingCopyLinks1076
