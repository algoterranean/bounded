import SourceGraph3470

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace G3470
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixBudget PaperI.PrefixGeneric
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
open scoped Classical

-- Exact marked two-block packing via the old bounded comprehension
-- scheme. Padding is zero and each real word's canonical length survives
-- the projection. A fixed standard number of components follows by nesting.
theorem pack_two_blocks (M:Model)(H:Satisfies M V0.Axiom)(X Y:M.Str)(B:M.Num) :
    ∃ W:M.Str,M.length W=suc M (M.add B B) ∧
      (∀i,strict M i B→(M.bit i W↔M.bit i X)) ∧
      (∀i,strict M i B→(M.bit (M.add B i) W↔M.bit i Y)) := by
  let s:=pairEnv X Y
  let F:=basic_facts M H s
  let N:=M.add B B
  let n:NEnv M:=fun _=>B
  let p:Formula:=.or (.eq (.var 0) (.add (.var 1) (.var 1)))
    (.or (.and (V0.lt (.var 0) (.var 1)) (.bit (.var 0) 0))
      (.someLE (.var 1) (.and (V0.lt (.var 0) (.var 2))
        (.and (.eq (.var 1) (.add (.var 2) (.var 0))) (.bit (.var 0) 1)))))
  let t:NTerm:=.add (.add (.var 0) (.var 0)) .one
  obtain ⟨W,hl,hbit⟩ := (V0.comp_semantics M p t n s).mp (H _ (V0.Axiom.compOf t p) n s)
  change M.le (M.length W) (suc M N) at hl
  have hf : ∀j,strict M j (suc M N)→
    (M.bit j W↔j=N∨(strict M j B∧M.bit j X)∨
      ∃i,M.le i B∧strict M i B∧j=M.add B i∧M.bit i Y) := by
    intro j hj
    exact hbit j hj
  have hmark:= (F.B11 N N).mp (le_refl F N)
  have hm: M.bit N W := (hf N hmark).mpr (Or.inl rfl)
  have hlen:=F.B7 _ _ hl (suc_le_of_strict F _ _ (F.L1 _ _ hm))
  have hBN:M.le B N:=F.B8 _ _
  refine ⟨W,hlen,?_,?_⟩
  · intro i hi
    have hin:=strict_le_trans F H s _ _ _ hi hBN
    have hin':=strict_le_trans F H s _ _ _ hin (le_suc F _ _ (le_refl F N))
    rw [hf i hin']
    constructor
    · intro h
      rcases h with he|⟨_,hb⟩|⟨j,hj,hjs,he,hb⟩
      · exact False.elim (hin.2 he)
      · exact hb
      · rw [he] at hi
        exact False.elim (hi.2 (F.B7 _ _ hi.1 (F.B8 _ _)))
    · intro h
      exact Or.inr (Or.inl ⟨hi,h⟩)
  · intro i hi
    have hh:=add_strict_left F H s i B B hi
    have hin:strict M (M.add B i) N:=hh
    have hin':=strict_le_trans F H s _ _ _ hin (le_suc F _ _ (le_refl F N))
    rw [hf _ hin']
    constructor
    · intro h
      rcases h with he|⟨hb,_⟩|⟨j,_,hj,he,h⟩
      · exact False.elim (hin.2 he)
      · exact False.elim (hb.2 (F.B7 _ _ hb.1 (F.B8 _ _)))
      · have he':i=j:=add_cancel_left F H s B i j he
        simpa [he'] using h
    · intro h
      exact Or.inr (Or.inr ⟨i,hi.1,hi,rfl,h⟩)

theorem project_block (M:Model)(H:Satisfies M V0.Axiom)(W:M.Str)(B off:M.Num) :
    ∃ T:M.Str,M.le (M.length T) B∧
      ∀i,strict M i B→(M.bit i T↔M.bit (M.add off i) W) := by
  let s:SEnv M:=fun _=>W
  let n:NEnv M:=fun i=>if i=0 then off else B
  let p:Formula:=.bit (.add (.var 1) (.var 0)) 0
  obtain ⟨T,hl,h⟩ := (V0.comp_semantics M p (.var 1) n s).mp (H _ (V0.Axiom.compOf (.var 1) p) n s)
  exact ⟨T,hl,h⟩

theorem block_unique (M:Model)(H:Satisfies M V0.Axiom)(B:M.Num)(X T:M.Str)
    (hX:M.le (M.length X) B)(hT:M.le (M.length T) B)
    (h:∀i,strict M i B→(M.bit i X↔M.bit i T)) : X=T := by
  let s:=pairEnv X T
  let F:=basic_facts M H s
  have hle : ∀U V:M.Str,M.le (M.length U) B→M.le (M.length V) B→
      (∀i,strict M i B→(M.bit i U↔M.bit i V))→M.le (M.length U) (M.length V) := by
    intro U V hu hv hh
    by_cases he:M.length U=M.zero
    · rw [he];exact F.B9 _
    · obtain ⟨j,_,hj⟩:=F.B12 _ he
      have hbit:=F.L2 j U hj
      have hlt:=strict_le_trans F H s _ _ _ (F.L1 _ _ hbit) hu
      have hbit' :=(hh j hlt).mp hbit
      rw [←hj]
      exact suc_le_of_strict F _ _ (F.L1 _ _ hbit')
  have hl:=F.B7 _ _ (hle X T hX hT h) (hle T X hT hX (fun i hi=>(h i hi).symm))
  exact strExt M H X T hl (fun i hi=>h i (strict_le_trans F H s _ _ _ hi hX))

#print axioms pack_two_blocks
#print axioms project_block
#print axioms block_unique
end G3470
