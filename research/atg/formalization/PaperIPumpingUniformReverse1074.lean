import PaperIPumpingHeapFinal1074

namespace ATG.PaperIPumpingUniformReverse1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarClosed ATG.GrammarTreeBundle
open ATG.PaperIPumpingReverse1073 ATG.PaperIPumpingTables1073
open ATG.PaperIPumpingHeapCoords1074 ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingPower1072
open ATG.GuardedResourcePrograms ATG.PaperIPumpingModelParse1073
open ATGPaperIIIV0Arith ATGPaperIIIPureBitLength

def UniformGrammar (M : Model) : Prop :=
  ∀ J : M.Num,M.le M.one J→
    ∃ w m e z : M.Num,∃ D G W T B : M.Str,
      Valid M (suc M J) w m e z D G W T B ∧
      (∀ a t,M.bit (pairM M a t) T↔termRule M a t) ∧
      (∀ a b c,M.bit (idxM M a b c) B↔binRule M J a b c)

theorem uniform_from_grammar (M : Model) (HV : Satisfies M V0.Axiom)
    (HG : UniformGrammar M) : UniformDoubling M := by
  intro J hj
  obtain ⟨w,m,e,z,D,G,W,T,B,hV,hT,hB⟩:=HG J hj
  refine ⟨suc M J,w,m,e,z,D,G,W,T,B,hV,rule_tables_doubling M J T B hT hB,hT,hB,?_⟩
  intro ss j n hlt hn X hX hzero
  exact heap_positive M HV ss j J n w m e z D G W T B X hn hlt hzero hT hB

theorem Once_implies_EXP_of_uniform_grammar (M : Model) (HV : Satisfies M V0.Axiom)
    (ns : NEnv M) (ss : SEnv M) (HG : UniformGrammar M) :
    Holds M ns ss Once→Holds M ns ss EXP :=
  Once_implies_EXP_of_uniform_bundles M HV ns ss (uniform_from_grammar M HV HG)

theorem Full_implies_EXP_of_uniform_grammar (M : Model) (HV : Satisfies M V0.Axiom)
    (ns : NEnv M) (ss : SEnv M) (HG : UniformGrammar M) :
    Holds M ns ss Full→Holds M ns ss EXP :=
  Full_implies_EXP_of_uniform_bundles M HV ns ss (uniform_from_grammar M HV HG)

#print axioms uniform_from_grammar
#print axioms Once_implies_EXP_of_uniform_grammar
#print axioms Full_implies_EXP_of_uniform_grammar
end ATG.PaperIPumpingUniformReverse1074
