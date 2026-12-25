import PaperIIINativeStateEdge

namespace ATGPaperIIINativeStateDNF
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeSelectorEdge ATGPaperIIINativeSelectorEdgeSound ATGPaperIIINativeStateOr ATGPaperIIINativeStateEdge
open ATG.GuardedResourcePrograms

/-- The actual MCVP DNF formula for the next control-state bit agrees with
    the genuine selected fixed-code rule (or frozen state). Both rails,
    not just positive bits, are computed. Width/rail hypotheses are explicit
    pending the complete native row-width and full mixed-field compiler. -/
theorem native_state_bit_DNF (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (n : NEnv M) (s : SEnv M) (z y p : M.Num)
    (hq : n 2=nv M C.q) (hy : M.le y (suc M (n 2))) (hp' : M.le p M.one)
    (P Y : M.Num→Prop)
    (shape : LocalShape M (n 2) (n 3) (n 4) z P)
    (rails : ∀ x p,M.le p M.one→(Y (literalKey M x p) ↔ (P x ↔ p=M.zero)))
    (bounds : ∀ S,StaticSelected M (n 2) (n 3) (n 4) z (s 0) S→
      SelectorBound M (n 5) S ∧ strict M (clauseKey M S M.zero) (n 0) ∧
      ∀ x p,M.le p M.one→Req M (n 2) (n 3) (n 4) S x (p=M.zero)→
        M.le x (n 0) ∧ strict M (literalKey M x p) (n 0)) :
    ∃ S d,Selected M (n 2) (n 3) (n 4) z (s 0) P S ∧ Dest M C S d ∧
      ((∃ clause,strict M clause (n 0) ∧ Edge M (nativeStateOr C) n s z clause (literalKey M y p) ∧
        ∀ u,strict M u (n 0)→Edge M nativeSelectorAnd n s z u clause→Y u) ↔
       (p=M.zero ↔ d=y)) := by
  let BF := basic_facts M HV s
  obtain ⟨S,hS⟩ := selected_exists BF HV s (n 2) (n 3) (n 4) z (s 0) P shape
  have hs := ((selected_dnf M HV s _ _ _ _ _ S P).mp hS).1
  have hc : M.le S.c (nv M (C.q+1)) := by
    rw [nv_suc,hq] at *
    exact hs.1
  obtain ⟨d,hd,hD,hDU⟩ := dest_total_unique M HV s E0 C hp S hc hs.2.2.2.2.2.2.2.2.2.1
    hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2
  have hd' : M.le d (suc M (n 2)) := by rw [hq,← nv_suc]; exact hd
  refine ⟨S,d,hS,hD,?_⟩
  constructor
  · rintro ⟨cl,hcl,ho,hA⟩
    obtain ⟨A,hAb,hclEq,hsA,e,he,hDest,y',hy',p',hp',heq,hPol⟩ :=
      (nativeStateOr_sem M C n s z cl (literalKey M y p)).mp ho
    have hPair := pairM_injective BF HV s _ _ _ _ heq
    have hyEq:y=y' := hPair.1
    have hpEq:p=p' := hPair.2
    subst y' p' cl
    obtain ⟨_,_,bound⟩ := bounds A hsA
    have hPicked := ((native_clause_selected M HV n s z M.zero A hAb (BF.B9 _) P Y rails bound hsA).mp hA).1
    have heA := selected_unique BF HV s _ _ _ _ _ _ shape A S hPicked hS
    subst A
    have heD := hDU e hDest
    subst e; exact hPol
  · intro H
    obtain ⟨hSb,hcl,bound⟩ := bounds S hs
    refine ⟨clauseKey M S M.zero,hcl,?_,?_⟩
    · exact (nativeStateOr_sem M C n s z _ _).mpr ⟨S,hSb,rfl,hs,d,hd',hD,y,hy,p,hp',rfl,H⟩
    · apply (native_clause_selected M HV n s z M.zero S hSb (BF.B9 _) P Y rails bound hs).mpr
      refine ⟨hS,?_⟩
      intro u hu he
      exact False.elim (BF.B1 _ he.symm)

end ATGPaperIIINativeStateDNF
#print axioms ATGPaperIIINativeStateDNF.native_state_bit_DNF
