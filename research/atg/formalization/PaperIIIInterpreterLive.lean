import PaperIIINativeDynamicChecker

namespace ATGPaperIIIInterpreterLive
open ATGPaperIIINativeCheckerLive
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF ATGPaperIIINativeRuleLookup
open ATGPaperIIINativePlan ATGPaperIIINativePhysicalLayout ATGPaperIIINativeFieldExact ATGPaperIIINativeCheckerRule
open ATGPaperIIINativeShapePreserve ATGPaperIIINativeShape
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1500000 in
theorem live_sem_decode (M : Model) (HV : Satisfies M V0.Axiom) (q b n T i c : M.Num) (E W F : M.Str) :
    Eval M (env6 q b n T i c) (strings E W F)
      (dynLiveStep .search (free 4) (free 5) 0) → LiveSem M q b n T i c E W F := by
  let BF:=basic_facts M HV (strings E W F)
  simp only [dynLiveStep,dynInputSymbol,dynReadWork,dynNextState,dynNextInput,dynNextWork,dynNextOutput,
    dynState,dynIn,dynHead,dynCell,dynOutLen,dynOutBit,dynScanRow,dynAction,dynCodeRow,
    dynBase,dynRankSize,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynQ,dynB,dynN,dynT,dynK,
    withDigits,fixedConj,twoBitValue,moveRelation,inputMoveRelation,leftMove,sameBit,
    existsN,all,imp,iff,lt,le,eq,bit,zero,one,succ,add,mul,numeral,free,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,
    Eval,evalTerm,push,env6,strings,evalNatTerm_generic,rankAddr,tapes,scans,fields,
    if_true,if_false,Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
    show (5:Nat)≠0 by decide,show (5:Nat)≠1 by decide,show (5:Nat)≠2 by decide,show (5:Nat)≠3 by decide,show (5:Nat)≠4 by decide,
    List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,List.singleton_append,List.foldl_cons,List.foldl_nil,
    List.getD_cons_zero,List.getD_cons_succ,show (2:Nat)*2=4 by decide,show (2:Nat)*6=12 by decide,show (4:Nat)*3^2=36 by decide]
  simp only [LiveSem,RowRead,baseM,rankSizeM,rowSizeM,headBaseM,inCol,headCol,cellCol,cellBaseM,outLenCol,outBaseM,outBitCol,
    PairRead,pairM,actionAtM,codeRowM,scanRowM,symbolM,inputMoveM,Move,suc,iff_iff_implies_and_implies]
  -- Move the final bit offset through addition (the actual checker takes
  -- successor of an absolute bit address for the low symbol bit).
  simp only [add_assoc BF HV (strings E W F),BF.B3,← BF.B4,← nv_one BF HV (strings E W F),
    numValue_nv,nv_mul BF,nv_add BF,if_pos rfl]
  rintro ⟨h,hh,hOld,a,ha,hSym,u,hu,v,hv,⟨h0,h1,_⟩,hRest⟩
  refine ⟨h,hh,hOld,a,ha,hSym,u,hu,v,hv,?_,?_,?_⟩
  · simp only [existsN,all,imp,iff,lt,le,eq,bit,zero,one,succ,add,mul,numeral,free,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,Eval,evalTerm,push,env6,strings,evalNatTerm_generic,
      add_assoc BF HV (strings E W F),BF.B3,← BF.B4,← nv_one BF HV (strings E W F),numValue_nv,nv_mul BF,nv_add BF] at h0
    exact h0
  · simp only [existsN,all,imp,iff,lt,le,eq,bit,zero,one,succ,add,mul,numeral,free,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,Eval,evalTerm,push,env6,strings,evalNatTerm_generic,
      add_assoc BF HV (strings E W F),BF.B3,← BF.B4,← nv_one BF HV (strings E W F),numValue_nv,nv_mul BF,nv_add BF] at h1
    exact h1
  · refine ⟨?_,?_,?_,?_⟩
    · obtain ⟨d,hd,hD,hRank⟩ := hRest.1
      exact ⟨d,hd,hD,fun j hj=>hRank j hj.1 hj⟩
    · exact hRest.2.1
    · intro j hj
      exact hRest.2.2.1 j hj.1 hj
    · have H:=hRest.2.2.2
      simp only [show Kind.search≠Kind.decision by decide,if_false,existsN,all,imp,iff,lt,le,eq,bit,zero,one,succ,add,mul,numeral,free,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,Eval,evalTerm,push,env6,strings,evalNatTerm_generic,List.foldl_cons,List.foldl_nil,
        add_assoc BF HV (strings E W F),BF.B3,← BF.B4,← nv_one BF HV (strings E W F),numValue_nv,nv_mul BF,nv_add BF] at H
      exact H

open ATGPaperIIINativeDynamicChecker ATGPaperIIIGenericScanRank

/-- Actual supplied original full dynamic certificate yields local legal
    row shapes and the complete live transition semantics at any live row. -/
theorem dynamic_full_view (M : Model) (HV : Satisfies M V0.Axiom) (q b n T : M.Num) (E W F : M.Str)
    (H : Eval M (env q b n T) (strings E W F) (dynamicBodyFormula .search)) :
    (∀ i,M.le i T→LocalShape M q n T i (RowRead M q b n T W i)) ∧
    (∀ i,strict M i T→∀ c,strict M c q→RowRead M q b n T W i c→LiveSem M q b n T i c E W F) := by
  let BF:=basic_facts M HV (strings E W F)
  simp only [dynamicBodyFormula,PaperI.NativeFormula.and,eq,bit,len,add,mul,succ,one,numeral,free,
    all,imp,lt,le,Eval,evalTerm,push,env,strings,evalNatTerm_generic,dynRankSize,dynRowSize,dynOutBase,
    dynCellBase,dynHeadBase,dynQ,dynB,dynN,dynT,dynK,tapes,if_true,if_false,Nat.one_ne_zero,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,
    show (3:Nat)≠1 by decide,show (2:Nat)*2=4 by decide,numValue_nv,nv_add BF,nv_mul BF] at H
  obtain ⟨_,_,_,_,_,hShape,hStep⟩:=H
  have HS : ∀ i,M.le i T→LocalShape M q n T i (RowRead M q b n T W i) := by
    intro i hi
    have h := hShape i hi
    rw [←shape_bind_formula,row_substitute] at h
    exact (literalShape_sem M HV q b n T i E W F).mp h
  refine ⟨HS,?_⟩
  intro i hi c hc hC
  have h := hStep i hi.1 hi
  rw [←step_bind_formula,row_substitute] at h
  simp only [dynStep,existsN,PaperI.NativeFormula.and,imp,lt,le,eq,bit,free,Eval,evalTerm,push,ATGPaperIIINativeShape.env5,strings,dynQ,
    dynState,dynBase,dynRankSize,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynB,dynN,dynT,dynK,
    numeral,zero,one,succ,add,mul,tapes,evalNatTerm_generic,if_true,if_false,Nat.one_ne_zero,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,
    show (3:Nat)≠2 by decide,show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,
    show (4:Nat)≠3 by decide,show (2:Nat)*2=4 by decide] at h
  obtain ⟨d,hd,hD,hlive,_⟩:=h
  obtain ⟨e,he,he'⟩:=(HS i hi.1).1
  have heq : d=c := by
    have hd' := (he' d hd).mp (by simpa only [RowRead,baseM,rankSizeM,rowSizeM,headBaseM,suc,zero_add BF HV (strings E W F),numValue_nv] using hD)
    have hc' := (he' c (le_suc BF _ _ hc.1)).mp (by simpa only [zero_add BF HV (strings E W F)] using hC)
    exact hd'.trans hc'.symm
  subst d
  have hl := hlive hc
  rw [←live_bind_formula,live_substitute] at hl
  exact live_sem_decode M HV q b n T i c E W F hl

end ATGPaperIIIInterpreterLive
#print axioms ATGPaperIIIInterpreterLive.live_sem_decode
#print axioms ATGPaperIIIInterpreterLive.dynamic_full_view
