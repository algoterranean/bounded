import PaperIVBalancedCompare1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079
noncomputable section
set_option maxHeartbeats 2000000

theorem lexical_formula_exact (M : Model) (i : M.Num) (A B : M.Str) :
    Eval M (push i (fun _=>M.zero)) (pairEnv A B) (lexicalF (free 0) 0) ↔
    LexLess M A B i := by
  simp [lexicalF,LexLess,strict,existsN,all,imp,iff,lt,bit,free,
    PaperI.NativeFormula.and,PaperI.NativeFormula.not,Eval,evalTerm,push,pairEnv,←and_assoc]
  grind

/-- Actual prefix-comparison word exists by a single bounded
comprehension, even at nonstandard represented width. -/
theorem lexical_state_exists (M : Model) (HV : Satisfies M V0.Axiom)
    (A B : M.Str) (w : M.Num) :
    ∃ Q : M.Str, M.le (M.length Q) (suc M w) ∧
      ∀ i,M.le i w→(M.bit i Q↔LexLess M A B i) := by
  let S:=pairEnv A B
  let F:=basic_facts M HV S
  obtain ⟨Q,hQ,hbits⟩:=comprehension_of_satisfies M HV (lexicalF (free 0) 0)
    (fun _=>M.zero) S (suc M w)
  exact ⟨Q,hQ,fun i hi=>(hbits i ((F.B11 _ _).mp hi)).trans (lexical_formula_exact M i A B)⟩

/-- A separate concrete prefix-state word with correct base, terminal
and recurrence exists whenever selected cost words are non-improving.
This does not yet merge it into the enlarged geometric witness arena. -/
theorem lexical_state_nonimproving (M : Model) (HV : Satisfies M V0.Axiom)
    (A B : M.Str) (w : M.Num) (hNo:¬LexLess M A B w) :
    ∃ Q : M.Str, M.le (M.length Q) (suc M w) ∧ ¬M.bit M.zero Q ∧ ¬M.bit w Q ∧
      (∀ i,strict M i w→
        (M.bit (suc M i) Q↔((M.bit i A↔M.bit i B)∧M.bit i Q)∨(¬M.bit i A∧M.bit i B))) := by
  let S:=pairEnv A B
  let F:=basic_facts M HV S
  obtain ⟨Q,hlen,hbits⟩:=lexical_state_exists M HV A B w
  refine ⟨Q,hlen,fun h=>lexLess_zero M F A B ((hbits _ (F.B9 _)).mp h),
    fun h=>hNo ((hbits _ (le_refl F _)).mp h),?_⟩
  intro i hi
  rw [hbits _ (suc_le_of_strict F _ _ hi),lexLess_suc M HV S A B i,hbits _ hi.1]

end
end ATG.PaperIVBalanced1085
