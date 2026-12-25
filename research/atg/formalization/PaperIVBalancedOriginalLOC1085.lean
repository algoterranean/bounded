import PaperIVBalancedOriginalCompiler1085
import PaperIVBalancedCmpFillComplete1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084

theorem comparator_fill_complete (M:Model):ComparatorFillComplete M :=by
  intro HV rp r w s Z hD hLayout hWF hNon
  exact cmp_trace_extend M HV rp r w s Z hD hWF hLayout.2.2 hNon

/-- Closed compiler theorem with no unresolved arithmetic or comparator
interface. Given two independently sized legal circuit descriptions and
actual output selectors, a bare V0 model contains an actual polynomial-size
sparse geometric target whose normalized rank-one witness existence is
equivalent to an original-source local optimum certificate. -/
theorem internal_original_loc_sparse (M:Model)(HV:Satisfies M V0.Axiom)
    (sN sC:SEnv M)(rN rC mN mC e w:M.Num)(Nout Cout:M.Str)
    (heN:M.le e rN)(heC:M.le e rC)
    (hN:GateWF M rN mN sN)(hC:GateWF M rC mC sC)
    (hn:SelectorWF M rN e Nout)(hc:PrefixSelectorWF M rC w Cout)
    (hChart:tableM M rN M.zero M.zero Nout):
    let R:=suc M (M.add rN rC); let L:=M.add mN mC
    ∃ rp D O, suc M rp=blockAreaM M R ∧
      suc M D=rectAreaM M (cmpMaxM M rp w) (pinRows M (cmpCountM M (glueCountM M (blockCountM M L) e) w)) ∧
      Eval M (numEnv D (outRowsM M (cmpMaxM M rp w) (pinRows M (cmpCountM M (glueCountM M (blockCountM M L) e) w)))) (strEnv O O) sparseInput ∧
      (Holds M (numEnv D (outRowsM M (cmpMaxM M rp w) (pinRows M (cmpCountM M (glueCountM M (blockCountM M L) e) w)))) (fun _=>O) sparseRankOnly
        ↔ OriginalLocalOpt M rN rC mN mC e w sN sC Nout Cout) :=
  internal_original_loc_sparse_of_fill M HV sN sC rN rC mN mC e w Nout Cout heN heC hN hC hn hc hChart
    (comparator_fill_complete M)

#print axioms comparator_fill_complete
#print axioms internal_original_loc_sparse
end ATG.PaperIVBalanced1085
