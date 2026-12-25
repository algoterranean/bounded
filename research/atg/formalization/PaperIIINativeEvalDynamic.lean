import PaperIIINativeDynamicChecker
import PaperIIINativeEvalLocal

namespace ATGPaperIIINativeDynamicChecker
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF ATGPaperIIINativePlan
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativeFieldExact ATGPaperIIINativeIteration
open ATGPaperIIINativeShape ATGPaperIIINativeCheckerLive ATGPaperIIINativeCheckerAccept
open ATGPaperIIINativePackedLocal ATGPaperIIINativePackedProject
open ATGPaperIIINativeShapePreserve
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIINativePlan ATGPaperIIINativePhysicalLayout ATGPaperIIINativeFieldExact
open ATGPaperIIINativeShape ATGPaperIIINativeCheckerLive ATGPaperIIINativeCheckerAccept
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector ATGPaperIIINativePlan
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativeFieldExact ATGPaperIIINativeShape
open ATGPaperIIINativePackedProject ATGPaperIIINativePackedLocal
set_option linter.unusedSimpArgs false
open ATGPaperIIINativeRailBound ATGPaperIIINativeInvariant ATGPaperIIINativePackedProject ATGPaperIIINativePackedLocal


theorem native_dynamic_at (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (E F : M.Str) (hE : FixedBits M E E0) (n T : M.Num)
    (hFlen : M.length F=suc M n) (hFmark : M.bit n F) (hEval : NativeEvalAt M C n T) :
    ∃ W,RankBits M W C.q ∧ M.le (nv M ((C.q+2)*width C.q)) (M.length W) ∧
      Eval M (env (nv M C.q) (nv M (width C.q)) n T) (strings E W F) (dynamicBodyFormula .search) := by
  let q:=nv M C.q
  let b:=nv M (width C.q)
  let BF:=basic_facts M HV (fun _=>F)
  obtain ⟨W,hL,hMark,hRank,hShape,hInit,hStep⟩ := native_packed_local_at M HV C E0 hp n T F hEval
  refine ⟨W,hRank,?_,?_⟩
  · rw [hL]; exact le_suc BF _ _ (BF.B8 _ _)
  let s:=strings E W F
  simp only [dynamicBodyFormula,PaperI.NativeFormula.and,eq,bit,len,add,mul,succ,one,numeral,free,
    all,imp,lt,le,Eval,evalTerm,push,env,strings,evalNatTerm_generic,dynRankSize,dynRowSize,dynOutBase,
    dynCellBase,dynHeadBase,dynQ,dynB,dynN,dynT,dynK,tapes,if_true,if_false,Nat.one_ne_zero,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,
    show (3:Nat)≠2 by decide,show (2:Nat)*2=4 by decide,ATGPaperIIINativeCheckerLive.numValue_nv,nv_add BF,nv_mul BF]
  refine ⟨hFlen,hFmark,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.reduceAdd,Nat.reduceEqDiff,if_false,ATGPaperIIINativeCheckerLive.numValue_nv,nv_add BF,nv_mul BF,totalM,rowSizeM,headBaseM,suc] using hL
  · simpa only [Nat.reduceAdd,Nat.reduceEqDiff,if_false,ATGPaperIIINativeCheckerLive.numValue_nv,nv_add BF,nv_mul BF,totalM,rowSizeM,headBaseM,suc] using hMark
  · exact init_accept M HV q b n T E W F hInit
  · intro i hi
    rw [← shape_bind_formula,row_substitute]
    exact (literalShape_sem M HV q b n T i E W F).mpr (hShape i hi)
  · intro i _ hi
    rw [← step_bind_formula,row_substitute]
    obtain ⟨S,P,hS,hP,hB,hStep⟩ := hStep i hi
    exact step_accept M HV C E0 hp E W F hE hRank n T i hi S P (hShape i hi.1) hS hP hB hStep

end ATGPaperIIINativeDynamicChecker
#print axioms ATGPaperIIINativeDynamicChecker.native_dynamic_at
