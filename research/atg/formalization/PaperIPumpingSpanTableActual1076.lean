import PaperIPumpingSpanTable1076
import PaperIPumpingPlacement1076

namespace ATG.PaperIPumpingInterval1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModEntail ATGPaperIIICNBarePow
open ATG.GuardedResourcePrograms ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingModelParse1073
open ATG.PaperIPumpingCopyOrigin1075
variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem spanIdx_bound (t f a N n:M.Num)(ht:M.le t N)(hf:M.le f (nv M 2))(ha:M.le a n):
    M.le (idxM M t f a) (idxM M N (nv M 2) n):=
  pairM_mono A HV ss _ _ _ _ (pairM_mono A HV ss _ _ _ _ ht hf) ha

theorem actual_span_table (k u v x y z C N N':M.Num)(P O:M.Str):
    ∃ S:M.Str,∀ address, M.bit address S ↔ SpanDesired M k u v x y z C N N' address P O :=by
  let K:=idxM M N' (nv M 2) (RepLength M k u v x y z)
  obtain ⟨S,hS,hSel⟩:=comprehension_of_satisfies M HV spanSelector
    (spanEnv M k u v x y z C N N') (spanStrings M P O) (suc M K)
  refine ⟨S,fun address=>?_⟩
  constructor
  · intro h
    have ht:=strict_le_trans A HV ss _ _ _ (A.L1 _ _ h) hS
    exact (spanSelector_exact M A HV ss _ _ _ _ _ _ _ _ _ _ _ _).mp ((hSel _ ht).mp h)
  · intro h
    have ht:M.le address K:=by
      obtain ⟨t,ht,tag,hTag,j,hj,r,hr,a,ha,b,hb,a',ha',b',hb',ht',hr',hO,hA,hB,hAddr,hPl⟩:=h
      rcases hAddr with rfl|rfl
      · exact spanIdx_bound A HV ss _ _ _ _ _ ht (nv_le A 1 2 (by decide)) ha'
      · exact spanIdx_bound A HV ss _ _ _ _ _ ht (le_refl A _) hb'
    exact (hSel _ ((A.B11 _ _).mp ht)).mpr
      ((spanSelector_exact M A HV ss _ _ _ _ _ _ _ _ _ _ _ _).mpr h)

#print axioms actual_span_table
end ATG.PaperIPumpingInterval1076
