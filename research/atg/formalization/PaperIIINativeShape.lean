import PaperIIINativeSelector

namespace ATGPaperIIINativeShape
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
set_option linter.unusedSimpArgs false

def env5 {M : Model} (q b n T i : M.Num) : NEnv M :=
  fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else i

def literalShape : Formula := dynShape .search (free 4) 0

theorem literalShape_sem (M : Model) (HV : Satisfies M V0.Axiom) (q b n T i : M.Num) (E W F : M.Str) :
    Eval M (env5 q b n T i) (strings E W F) literalShape ↔
      LocalShape M q n T i (RowRead M q b n T W i) := by
  let BF := basic_facts M HV (strings E W F)
  simp only [literalShape,dynShape,hotExists,hotAccess,dynState,dynIn,dynHead,dynCell,dynOutLen,dynOutBit,
    dynBase,dynRankSize,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynQ,dynB,dynN,dynT,dynK,
    twoBitValue,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,imp,iff,
    all,existsN,free,eq,le,lt,bit,len,add,mul,zero,one,succ,numeral,Eval,evalTerm,push,env5,strings,
    evalNatTerm_generic,tapes,if_true,if_false,Nat.one_ne_zero,show (2:Nat)≠0 by decide,
    show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
    show (2:Nat)*2=4 by decide]
  -- Normalize physical address additions exactly, including the literal zero offsets.
  simp only [LocalShape,Hot,PairRead,RowRead,baseM,rankSizeM,rowSizeM,headBaseM,
    inCol,headCol,cellCol,cellBaseM,outBaseM,outLenCol,outBitCol,suc,BF.B3,
    add_assoc BF HV (strings E W F),zero_add BF HV (strings E W F),iff_iff_implies_and_implies]
  constructor
  · rintro ⟨⟨c,hc,_,hC⟩,⟨h,hh,_,hH⟩,hwork,⟨l,hli,⟨hl,hL⟩,hOut⟩⟩
    refine ⟨⟨c,hc,hC⟩,⟨h,hh,hH⟩,?_,⟨l,hli,⟨hl,hL⟩,hOut⟩⟩
    intro j hj
    obtain ⟨⟨h,hhi,⟨hh',hH⟩⟩,hcell⟩ := hwork j hj.1 hj
    exact ⟨⟨h,hhi,⟨hh',hH⟩⟩,hcell⟩
  · rintro ⟨⟨c,hc,hC⟩,⟨h,hh,hH⟩,hwork,⟨l,hli,⟨hl,hL⟩,hOut⟩⟩
    refine ⟨⟨c,hc,hc,hC⟩,⟨h,hh,hh,hH⟩,?_,⟨l,hli,⟨hl,hL⟩,hOut⟩⟩
    intro j hj hj'
    obtain ⟨⟨h,hhi,⟨hh',hH⟩⟩,hcell⟩ := hwork j hj'
    exact ⟨⟨h,hhi,⟨hh',hH⟩⟩,hcell⟩

end ATGPaperIIINativeShape
#print axioms ATGPaperIIINativeShape.literalShape_sem
