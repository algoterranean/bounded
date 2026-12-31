import TrimProjection3478
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace G3478
open G3470 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.PrefixInternal PaperI.PrefixAcquire
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier

def lenRule : Formula :=
  .and (.or (.eq (.var 0) .zero)
    (.someLE (.var 0) (.and (.eq (.add (.var 0) .one) (.var 1)) (.bit (.var 0) 1))))
    (.allLE (.var 1) (.implies (V0.lt (.var 0) (.var 2))
      (.implies (.le (.var 1) (.var 0)) (.not (.bit (.var 0) 1)))))

theorem lenRule_sem (M:Model)(s:SEnv M)(T:M.Str)(n:NEnv M) :
    Eval M n (replaceTrace M s T) lenRule ↔ LengthRule M (n 1) (n 0) T := by
  change (_ ∧ (∀j,M.le j (n 1)→strict M j (n 1)→M.le (n 0) j→¬M.bit j T)) ↔ _
  constructor
  · rintro ⟨h,hj⟩; exact ⟨h,fun j hlt=>hj j hlt.1 hlt⟩
  · rintro ⟨h,hj⟩; exact ⟨h,fun j _ hlt=>hj j hlt⟩

def shifted (p:Formula) : Formula :=
  subBound (fun i=>.var (i+2)) id (eraseSE p)

def fixedWitnessMatrix (p:Formula):Formula :=
  .someLE (.var 0) (.and lenRule (trimF (.var 0) (.var 1) (shifted p)))

theorem shifted_noSE (p:Formula):NoSE (shifted p)=true:=
  noSE_sub (eraseSE p) (erase_noSE p) _ _

theorem shifted_sem (M:Model)(H:Satisfies M V0.Axiom)(p:Formula)
    (n:NEnv M)(s:SEnv M)(l B:M.Num):
    Eval M (push l (push B n)) s (shifted p) ↔ Eval M n s p := by
  rw [shifted,eval_subBound]
  exact erase_exact M H p _ _

theorem fixed_matrix_exact (M:Model)(H:Satisfies M V0.Axiom)
    (p:Formula)(n:NEnv M)(s:SEnv M)(B:M.Num)(T:M.Str):
    Eval M (push B n) (replaceTrace M s T) (fixedWitnessMatrix p) ↔
      ∃Y:M.Str,Block M B T Y∧Eval M n (replaceTrace M s Y) p := by
  change (∃l,M.le l B ∧ Eval M (push l (push B n)) (replaceTrace M s T) lenRule ∧
     Eval M (push l (push B n)) (replaceTrace M s T) (trimF (.var 0) (.var 1) (shifted p))) ↔ _
  constructor
  · rintro ⟨l,hl,hRule,h⟩
    obtain ⟨Y,hY⟩:=total_block_projection M H B T
    have hL: M.length Y=l:=(length_rule_exact M H B l T Y hY hl).mp ((lenRule_sem M s T _).mp hRule)
    have htrim:= (trimF_exact M s T Y B hY.2 (shifted p) (shifted_noSE p)
       (push l (push B n)) (.var 0) (.var 1) hL.symm rfl).mp h
    exact ⟨Y,hY,(shifted_sem M H p n _ l B).mp htrim⟩
  · rintro ⟨Y,hY,h⟩
    let l:=M.length Y
    have hRule:LengthRule M B l T:=(length_rule_exact M H B l T Y hY hY.1).mpr rfl
    have hp:Eval M (push l (push B n)) (replaceTrace M s Y) (shifted p):=(shifted_sem M H p n _ l B).mpr h
    exact ⟨l,hY.1,(lenRule_sem M s T _).mpr hRule,(trimF_exact M s T Y B hY.2 (shifted p) (shifted_noSE p) _ _ _ rfl rfl).mpr hp⟩

theorem fixed_witness_equiv (M:Model)(H:Satisfies M V0.Axiom)
    (p:Formula)(n:NEnv M)(s:SEnv M)(B:M.Num):
    (∃T:M.Str,M.length T=suc M B ∧
      Eval M (push B n) (replaceTrace M s T) (fixedWitnessMatrix p)) ↔
      ∃Y:M.Str,M.le (M.length Y) B∧Eval M n (replaceTrace M s Y) p := by
  constructor
  · rintro ⟨T,hT,h⟩
    obtain ⟨Y,hY,hp⟩:=(fixed_matrix_exact M H p n s B T).mp h
    exact ⟨Y,hY.1,hp⟩
  · rintro ⟨Y,hY,hp⟩
    obtain ⟨T,hT,hBlock⟩:=total_marked_padding M H B Y hY
    exact ⟨T,hT,(fixed_matrix_exact M H p n s B T).mpr ⟨Y,hBlock,hp⟩⟩

#print axioms lenRule_sem
#print axioms shifted_noSE
#print axioms shifted_sem
#print axioms fixed_matrix_exact
#print axioms fixed_witness_equiv
end G3478
