import PaperIIIInterpreterAllCommands

namespace ATGPaperIIIInterpreterInitMemory
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativeSelector ATGPaperIIINativePlan ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory
open ATGPaperIIIInterpreterChronology ATGPaperIIIInterpreterCheckpoint ATGPaperIIIInterpreterAllCommands
open ATGPaperIIINativeCheckerLive
set_option linter.unusedSimpArgs false

/-- The literal original dynamic initial clause gives both real work origins
    and blank trits at every physical work cell through the represented T. -/
theorem initial_memory (M : Model) (HV : Satisfies M V0.Axiom) (n T : M.Num) (E W F : M.Str)
    (H : Eval M (env (nv M Bq) (nv M (width Bq)) n T) (strings E W F) (dynamicBodyFormula .search)) :
    ∀ j : Nat,j<2→BHead M n T W M.zero j M.zero ∧
      ∀ x,M.le x T→BCell M n T W M.zero j x M.zero := by
  let BF:=basic_facts M HV (strings E W F)
  simp only [dynamicBodyFormula,PaperI.NativeFormula.and,eq,bit,len,add,mul,succ,one,numeral,free,
    all,imp,lt,le,Eval,evalTerm,push,env,strings,evalNatTerm_generic,dynRankSize,dynRowSize,dynOutBase,
    dynCellBase,dynHeadBase,dynQ,dynB,dynN,dynT,dynK,tapes,if_true,if_false,Nat.one_ne_zero,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,
    show (3:Nat)≠1 by decide,show (2:Nat)*2=4 by decide,numValue_nv,nv_add BF,nv_mul BF] at H
  have hinit:=H.2.2.2.2.1
  simp only [dynInitial,dynState,dynIn,dynHead,dynCell,dynOutLen,dynBase,dynRankSize,dynRowSize,dynOutBase,dynCellBase,
    dynHeadBase,dynQ,dynB,dynN,dynT,dynK,tapes,twoBitValue,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,all,imp,lt,eq,bit,zero,one,succ,add,mul,numeral,free,Eval,evalTerm,push,env,strings,
    evalNatTerm_generic,if_true,if_false,Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (2:Nat)*2=4 by decide,numValue_nv] at hinit
  intro j hj
  have hJ := nv_strict BF j 2 hj
  obtain ⟨hHead,hCells⟩:=hinit.2.2.1 (nv M j) hJ.1 hJ
  refine ⟨?_,?_⟩
  · simpa only [BHead,BRead,RowRead,baseM,rankSizeM,rowSizeM,headBaseM,headCol,suc] using hHead
  · intro x hx
    have hc := hCells x hx
    obtain ⟨h10,h20,_⟩:=oneDistinct BF HV (strings E W F)
    rcases hc with ⟨_,hc⟩|⟨he,_⟩|⟨he,_⟩
    · have hh : ¬BRead M n T W M.zero (cellCol M (nv M Bq) n T (nv M j) x) ∧
        ¬BRead M n T W M.zero (suc M (cellCol M (nv M Bq) n T (nv M j) x)) := by
        simpa only [BRead,RowRead,baseM,rankSizeM,rowSizeM,headBaseM,cellCol,cellBaseM,suc,
          ← add_assoc BF HV (strings E W F),show (3:Nat)≠2 by decide,if_false] using hc
      exact Or.inl ⟨rfl,hh.1,hh.2⟩
    · exact False.elim (h10 he.symm)
    · exact False.elim (h20 he.symm)

theorem first_checkpoint_memory (M : Model) (HV : Satisfies M V0.Axiom) (n T : M.Num) (E W F : M.Str)
    (hE : FixedBits M E BMarked)
    (H : Eval M (env (nv M Bq) (nv M (width Bq)) n T) (strings E W F) (validNativeTraceFormula .search))
    (hT : strict M M.zero T) :
    BCheckpoint M n T W (commandTime M M.zero 0) (state 0 0 0 0 0) ∧
    ∀ j : Nat,j<2→BHead M n T W (commandTime M M.zero 0) j M.zero ∧
      ∀ x,M.le x T→BCell M n T W (commandTime M M.zero 0) j x M.zero := by
  let BF:=basic_facts M HV (fun _=>W)
  obtain ⟨hC,hSame⟩:=first_checkpoint M HV n T E W F (B_view M HV n T E W F hE H) hT
  refine ⟨hC,?_⟩
  intro j hj
  obtain ⟨hHead,hCell⟩:=initial_memory M HV n T E W F H.2 j hj
  exact ⟨((hSame j hj).1 _ (BF.B9 _)).mp hHead,
    fun x hx=>((hSame j hj).2 x hx _).mp (hCell x hx)⟩

end ATGPaperIIIInterpreterInitMemory
#print axioms ATGPaperIIIInterpreterInitMemory.initial_memory
#print axioms ATGPaperIIIInterpreterInitMemory.first_checkpoint_memory
