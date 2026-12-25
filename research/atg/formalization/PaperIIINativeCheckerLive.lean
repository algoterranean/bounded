import PaperIIINativeCheckerRule

namespace ATGPaperIIINativeCheckerLive
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF ATGPaperIIINativeRuleLookup
open ATGPaperIIINativePlan ATGPaperIIINativePhysicalLayout ATGPaperIIINativeFieldExact ATGPaperIIINativeCheckerRule
open ATGPaperIIINativeShapePreserve ATGPaperIIINativeShape
set_option linter.unusedSimpArgs false

def env6 {M : Model} (q b n T i c : M.Num) : NEnv M :=
  fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then i else c

theorem numValue_nv (M : Model) (k : Nat) : numValue M k=nv M k := by
  induction k with
  | zero=>rfl
  | succ k ih=>change M.add (numValue M k) M.one=M.add (nv M k) M.one; rw [ih]

def LiveSem (M : Model) (q b n T i c : M.Num) (E W F : M.Str) : Prop :=
  let old := RowRead M q b n T W i
  let new := RowRead M q b n T W (suc M i)
  ∃ h,M.le h (suc M n) ∧ old (inCol M q h) ∧
    ∃ a,M.le a (nv M 3) ∧ symbolM M n F h a ∧
      ∃ u,M.le u (nv M 2) ∧ ∃ v,M.le v (nv M 2) ∧
        let r := scanRowM M c a u v
        (∃ h0,M.le h0 T ∧ old (headCol M q n T M.zero h0) ∧ PairRead M old (cellCol M q n T M.zero h0) u) ∧
        (∃ h1,M.le h1 T ∧ old (headCol M q n T M.one h1) ∧ PairRead M old (cellCol M q n T M.one h1) v) ∧
        (∃ d,M.le d (suc M q) ∧ new d ∧ ∀ j,strict M j b→
          (M.bit (M.add (codeRowM M q b r) j) E ↔ M.bit (M.add (M.mul d b) j) W)) ∧
        (∃ a,M.le a (nv M 2) ∧ pairM M E (actionAtM M q b r (nv M 2)) a ∧
          ∃ h',M.le h' (suc M n) ∧ new (inCol M q h') ∧ inputMoveM M h h' a (suc M n)) ∧
        (∀ j,strict M j (nv M 2)→∃ h,M.le h T ∧ old (headCol M q n T j h) ∧
          ∃ h',M.le h' T ∧ new (headCol M q n T j h') ∧
          ∃ wr,M.le wr (nv M 2) ∧ pairM M E (actionAtM M q b r j) wr ∧
          ∃ mv,M.le mv (nv M 2) ∧ pairM M E (actionAtM M q b r (M.add (nv M 3) j)) mv ∧
            Move M h h' mv ∧ ∀ x,M.le x T→
              (x=h→PairRead M new (cellCol M q n T j x) wr) ∧
              (x≠h→(old (cellCol M q n T j x) ↔ new (cellCol M q n T j x)) ∧
                (old (suc M (cellCol M q n T j x)) ↔ new (suc M (cellCol M q n T j x))))) ∧
        (∃ l,M.le l T ∧ old (outLenCol M q n T l) ∧ ∃ l',M.le l' T ∧ new (outLenCol M q n T l') ∧
          ∃ act,M.le act (nv M 2) ∧ pairM M E (actionAtM M q b r (nv M 5)) act ∧
          ((act=M.zero ∧ l'=l) ∨ (act≠M.zero ∧ l'=suc M l ∧
            (new (outBitCol M q n T l) ↔ act=nv M 2))) ∧
          ∀ j,M.le j T→strict M j l→(old (outBitCol M q n T j) ↔ new (outBitCol M q n T j)))

/- The original bounded live clause has precisely the semantic shape above.
    Exact physical offsets and pair bit relations, no alternative checker. -/
set_option maxHeartbeats 1500000 in
theorem live_sem_accept (M : Model) (HV : Satisfies M V0.Axiom) (q b n T i c : M.Num) (E W F : M.Str) :
    LiveSem M q b n T i c E W F → Eval M (env6 q b n T i c) (strings E W F)
      (dynLiveStep .search (free 4) (free 5) 0) := by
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
  rintro ⟨h,hh,hOld,a,ha,hSym,u,hu,v,hv,h0,h1,hRest⟩
  refine ⟨h,hh,hOld,a,ha,hSym,u,hu,v,hv,⟨?_,?_,trivial⟩,?_⟩
  · simp only [existsN,all,imp,iff,lt,le,eq,bit,zero,one,succ,add,mul,numeral,free,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,Eval,evalTerm,push,env6,strings,evalNatTerm_generic]
    simp only [add_assoc BF HV (strings E W F),BF.B3,← BF.B4,← nv_one BF HV (strings E W F),numValue_nv,nv_mul BF,nv_add BF]
    exact h0
  · simp only [existsN,all,imp,iff,lt,le,eq,bit,zero,one,succ,add,mul,numeral,free,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,Eval,evalTerm,push,env6,strings,evalNatTerm_generic]
    simp only [add_assoc BF HV (strings E W F),BF.B3,← BF.B4,← nv_one BF HV (strings E W F),numValue_nv,nv_mul BF,nv_add BF]
    exact h1
  · refine ⟨?_,?_,?_,?_⟩
    · obtain ⟨d,hd,hD,hRank⟩ := hRest.1
      exact ⟨d,hd,hD,fun j _ hj=>hRank j hj⟩
    · exact hRest.2.1
    · intro j _ hj
      exact hRest.2.2.1 j hj
    · simp only [show Kind.search≠Kind.decision by decide,if_false,existsN,all,imp,iff,lt,le,eq,bit,zero,one,succ,add,mul,numeral,free,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,Eval,evalTerm,push,env6,strings,evalNatTerm_generic,List.foldl_cons,List.foldl_nil]
      simp only [add_assoc BF HV (strings E W F),BF.B3,← BF.B4,← nv_one BF HV (strings E W F),numValue_nv,nv_mul BF,nv_add BF]
      exact hRest.2.2.2

end ATGPaperIIINativeCheckerLive
#print axioms ATGPaperIIINativeCheckerLive.numValue_nv
#print axioms ATGPaperIIINativeCheckerLive.live_sem_accept
