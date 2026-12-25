import PaperIPumpingGrammarJoin1075
import PaperIPumpingProjection1075

/-! Complete actual bare-V0 reverse pumping implication. The physical
grammar generator, exact rule projection, and positive heap parse are
all instantiated with checked constructions; no UniformGrammar or
UniformDoubling premise survives. -/
namespace ATG.PaperIPumpingActualReverse1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperIPumpingGrammarJoin1075
open ATG.PaperIPumpingUniformReverse1074 ATG.PaperIPumpingReverse1073
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingPower1072

theorem projection_actual (M:Model)(HV:Satisfies M V0.Axiom)(ss:SEnv M):
    ProjectionMaker M HV ss:=by
  intro J q w z D G T B hJ hq hpow hz hG HD HG HT HB
  exact ATG.PaperIPumpingProjection1075.projection_construct (ATGPaperIIIV0Arith.basic_facts M HV ss) HV ss M HV ss D G T B J q w z hJ hpow HD HG HT HB

theorem uniform_grammar (M:Model)(HV:Satisfies M V0.Axiom)(ss:SEnv M):UniformGrammar M:=
  uniform_grammar_from_projection M HV ss (projection_actual M HV ss)

theorem uniform_doubling (M:Model)(HV:Satisfies M V0.Axiom)(ss:SEnv M):UniformDoubling M:=
  uniform_from_grammar M HV (uniform_grammar M HV ss)

theorem Once_implies_EXP (M:Model)(HV:Satisfies M V0.Axiom)(ns:NEnv M)(ss:SEnv M):
    Holds M ns ss Once → Holds M ns ss EXP:=
  Once_implies_EXP_of_uniform_bundles M HV ns ss (uniform_doubling M HV ss)

theorem Full_implies_EXP (M:Model)(HV:Satisfies M V0.Axiom)(ns:NEnv M)(ss:SEnv M):
    Holds M ns ss Full → Holds M ns ss EXP:=
  Full_implies_EXP_of_uniform_bundles M HV ns ss (uniform_doubling M HV ss)

#print axioms projection_actual
#print axioms uniform_grammar
#print axioms uniform_doubling
#print axioms Once_implies_EXP
#print axioms Full_implies_EXP
end ATG.PaperIPumpingActualReverse1075
