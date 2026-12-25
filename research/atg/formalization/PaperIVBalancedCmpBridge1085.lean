import PaperIVBalancedCmpSem1085

/-! Complete actual extension of any old gate source by the unsigned
strict-cost comparator and zero pins, followed by literal sparse rank
compiler. The final predicate exposes the old gate checks and exact
comparator trace, not just existence of an unspecified target point. -/
namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084

def costWFFormula : Formula :=
  (all (free 1) fun i=>imp (lt i (free 1)) (existsN (free 0) fun v=>
    and (table (free 0) i v 4)
      (all (free 0) fun w=>imp (table (free 0) i w 4) (eq w v)))) 0

theorem costWF_formula_semantics (M:Model) (n:NEnv M) (s:SEnv M) :
    Eval M n s costWFFormula ↔ CostWF M (n 0) (n 1) s := by
  simp [costWFFormula,CostWF,table,tableM,index,indexM,dim,strict,all,existsN,free,bit,eq,lt,imp,
    PaperI.NativeFormula.and,add,mul,one,succ,suc,Eval,evalTerm,push,evalNatTerm_generic]

theorem uniform_cmp_compiler (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (rp r m w:M.Num) (hD:suc M rp=blockAreaM M r)
    (hWF:GateWF M rp m s) (hC:CostWF M r w s) :
    ∃ q,CmpEmit M rp r m w s q ∧ GateWF M (cmpMaxM M rp w) (cmpCountM M m w) q := by
  obtain ⟨q,h⟩:=cmp_tables_exist M HV rp r m w s
  exact ⟨q,h,cmp_descriptor_WF M HV s q rp r m w hD h hWF hC⟩

theorem uniform_cmp_sparse (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (rp r m w z:M.Num) (hD:suc M rp=blockAreaM M r)
    (hz:M.le z rp) (hWF:GateWF M rp m s) (hC:CostWF M r w s) :
    ∃ q Q I R O,CmpEmit M rp r m w s q ∧
      PinnedSource M (cmpMaxM M rp w) (cmpCountM M m w) z M.zero q Q ∧
      GateWord M (cmpMaxM M rp w) (pinRows M (cmpCountM M m w)) Q I ∧
      suc M R=rectAreaM M (cmpMaxM M rp w) (pinRows M (cmpCountM M m w)) ∧
      EmittedWord M (cmpMaxM M rp w) (pinRows M (cmpCountM M m w)) I O ∧
      Eval M (numEnv R (outRowsM M (cmpMaxM M rp w) (pinRows M (cmpCountM M m w)))) (strEnv O O) sparseInput ∧
      (Holds M (numEnv R (outRowsM M (cmpMaxM M rp w) (pinRows M (cmpCountM M m w)))) (fun _=>O) sparseRankOnly ↔
        ∃ W,VLayout M (cmpMaxM M rp w) W ∧ CmpOldChecks M rp m s W ∧ CmpTrace M rp r w s W ∧ ¬M.bit z W) := by
  let F:=basic_facts M HV s
  obtain ⟨q,hq,hW⟩:=uniform_cmp_compiler M HV s rp r m w hD hWF hC
  obtain ⟨Q,I,R,O,hQ,hI,hR,hO,hS,hE⟩:=pinned_sparse_reduction M HV (cmpMaxM M rp w) (cmpCountM M m w)
    z M.zero q (cmp_old_coord M HV s rp w z hz) (F.B9 _) hW
  refine ⟨q,Q,I,R,O,hq,hQ,hI,hR,hO,hS,hE.trans ?_⟩
  apply exists_congr
  intro W
  constructor
  · rintro ⟨hW,hz0,hz1⟩
    obtain ⟨hl,ho,ht⟩:=(cmp_witness_iff M HV s q rp r m w hD hq hC W).mp hW
    exact ⟨hl,ho,ht,hz0⟩
  · rintro ⟨hl,ho,ht,hz0⟩
    exact ⟨(cmp_witness_iff M HV s q rp r m w hD hq hC W).mpr ⟨hl,ho,ht⟩,hz0,hl.2.2⟩

end ATG.PaperIVBalanced1085
