import PaperIIINativeCheckerAccept
import PaperIIINativePackedLocal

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

-- Scope substitution for the literal selected live clause.
def movedLive : Formula := dynLiveStep .search (fun d=>.var (d+5)) (free 0) 0
-- q,b,n,T,i move by one due to selected state binder, but dyn free
-- variables are syntactically shifted via the entire formula.
def movedLive' : Formula := dynLiveStep .search (free 4) (free 5) 0

-- Rather than use a redefined live checker, substitute the exact original
-- syntax through the outer state binder's free numeric environment.
theorem live_substitute (M : Model) (q b n T i c : M.Num) (E W F : M.Str) :
    Eval M (push c (ATGPaperIIINativeShape.env5 q b n T i)) (strings E W F)
      (subBound (fun j=>if 5≤j then .var 0 else .var (j+1)) id movedLive') ↔
    Eval M (env6 q b n T i c) (strings E W F) movedLive' := by
  rw [eval_subBound]
  have hn : subNEnv M (push c (ATGPaperIIINativeShape.env5 q b n T i)) (strings E W F)
      (fun j=>if 5≤j then .var 0 else .var (j+1))=env6 q b n T i c := by
    funext j
    by_cases h0:5≤j
    · have hn : j≠0 ∧ j≠1 ∧ j≠2 ∧ j≠3 ∧ j≠4 := by omega
      simp [subNEnv,h0,evalTerm,push,env6,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2]
    · have H : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
      rcases H with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [hn]
  rfl

-- Actual original initial clause, based on each correctly marked physical bit.
theorem init_accept (M : Model) (HV : Satisfies M V0.Axiom)
    (q b n T : M.Num) (E W F : M.Str)
    (H : ∀ f,Well M q n T f→(RowRead M q b n T W M.zero (addr M q n T f) ↔
      nativeInitTruth M q n T (addr M q n T f))) :
    Eval M (env q b n T) (strings E W F) (dynInitial .search 0) := by
  let s := strings E W F
  let BF:=basic_facts M HV s
  have Hf (f : Field M) (hf : Well M q n T f) :
      RowRead M q b n T W M.zero (addr M q n T f) ↔
      f=.state M.zero ∨ f=.input M.zero ∨ f=.head M.zero M.zero ∨ f=.head M.one M.zero ∨ f=.outLen M.zero := by
    rw [H f hf]
    constructor
    · intro h
      rcases h with h|h|h|h|h
      · exact Or.inl (field_injective BF HV s q n T f (.state M.zero) hf (BF.B9 _) h)
      · exact Or.inr (Or.inl (field_injective BF HV s q n T f (.input M.zero) hf (BF.B9 _) h))
      · exact Or.inr (Or.inr (Or.inl (field_injective BF HV s q n T f (.head M.zero M.zero) hf ⟨BF.B9 _,BF.B9 _⟩ h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (field_injective BF HV s q n T f (.head M.one M.zero) hf ⟨le_refl BF _,BF.B9 _⟩ h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (field_injective BF HV s q n T f (.outLen M.zero) hf (BF.B9 _) h))))
    · rintro (rfl|rfl|rfl|rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hState := (Hf (.state M.zero) (BF.B9 _)).mpr (Or.inl rfl)
  have hIn := (Hf (.input M.zero) (BF.B9 _)).mpr (Or.inr (Or.inl rfl))
  have hLen := (Hf (.outLen M.zero) (BF.B9 _)).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simp only [dynInitial,dynState,dynIn,dynHead,dynCell,dynOutLen,dynBase,dynRankSize,dynRowSize,dynOutBase,dynCellBase,
    dynHeadBase,dynQ,dynB,dynN,dynT,dynK,tapes,twoBitValue,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,all,imp,lt,eq,bit,zero,one,succ,add,mul,numeral,free,Eval,evalTerm,push,env,strings,
    evalNatTerm_generic,if_true,if_false,Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,show (2:Nat)*2=4 by decide]
  refine ⟨hState,hIn,?_,hLen⟩
  intro j _ hj
  have ht : M.le j M.one := by rw [← nv_one BF HV s]; exact (BF.B11 _ _).mpr hj
  refine ⟨?_,?_⟩
  · obtain h|h := tape_cases M HV s j hj <;> subst j
    · exact (Hf (.head M.zero M.zero) ⟨BF.B9 _,BF.B9 _⟩).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · have H := (Hf (.head M.one M.zero) ⟨le_refl BF _,BF.B9 _⟩).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      simpa only [addr,RowRead,baseM,rankSizeM,rowSizeM,headBaseM,headCol,suc,← nv_one BF HV s,numValue_nv] using H
  · intro x hx
    have H0 := Hf (.cell j x M.zero) ⟨ht,hx,BF.B9 _⟩
    have H1 := Hf (.cell j x M.one) ⟨ht,hx,le_refl BF _⟩
    have h0 : ¬RowRead M q b n T W M.zero (cellCol M q n T j x) := by simpa [addr,BF.B3] using H0
    have h1 : ¬RowRead M q b n T W M.zero (suc M (cellCol M q n T j x)) := by simpa [addr] using H1
    exact Or.inl ⟨trivial,h0,by simpa [RowRead,baseM,rankSizeM,rowSizeM,headBaseM,cellCol,cellBaseM,suc,
      ← ATGPaperIIIV0Arith.add_assoc BF HV s] using h1⟩

end ATGPaperIIINativeDynamicChecker

namespace ATGPaperIIINativeDynamicChecker
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIINativePlan ATGPaperIIINativePhysicalLayout ATGPaperIIINativeFieldExact
open ATGPaperIIINativeShape ATGPaperIIINativeCheckerLive ATGPaperIIINativeCheckerAccept

theorem live_bind_formula :
    subBound (fun j=>if 5≤j then .var 0 else .var (j+1)) id movedLive' =
    dynLiveStep .search (free 4) (fun d=>.var (d-1)) 1 := rfl

theorem step_accept (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (E W F : M.Str) (hE : FixedBits M E E0) (hRank : RankBits M W C.q)
    (n T i : M.Num) (hi : strict M i T) (S : Selector M) (P : Plan M)
    (hShape : LocalShape M (nv M C.q) n T i (RowRead M (nv M C.q) (nv M (width C.q)) n T W i))
    (hS : Selected M (nv M C.q) n T i F (RowRead M (nv M C.q) (nv M (width C.q)) n T W i) S)
    (hP : PlanFor M C n S P) (hB : PlanBounds M C n i P)
    (hStep : ∀ f,Well M (nv M C.q) n T f→
      (RowRead M (nv M C.q) (nv M (width C.q)) n T W (suc M i) (addr M (nv M C.q) n T f) ↔
      FieldTruth M (nv M C.q) n T S P (RowRead M (nv M C.q) (nv M (width C.q)) n T W i) f)) :
    Eval M (ATGPaperIIINativeShape.env5 (nv M C.q) (nv M (width C.q)) n T i) (strings E W F) (dynStep .search (free 4) 0) := by
  let q:=nv M C.q
  let b:=nv M (width C.q)
  let s:=strings E W F
  let BF:=basic_facts M HV s
  have hc := hS.1
  have hcBit := hS.2.1
  simp only [dynStep,existsN,PaperI.NativeFormula.and,imp,lt,le,eq,bit,free,Eval,evalTerm,push,ATGPaperIIINativeShape.env5,strings,dynQ,
    dynState,dynBase,dynRankSize,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynB,dynN,dynT,dynK,
    numeral,zero,one,succ,add,mul,tapes,evalNatTerm_generic,if_true,if_false,Nat.one_ne_zero,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,
    show (3:Nat)≠2 by decide,show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,
    show (4:Nat)≠3 by decide,show (2:Nat)*2=4 by decide]
  refine ⟨S.c,hc,hcBit,?_,?_⟩
  · intro live
    rw [← live_bind_formula,live_substitute]
    exact live_sem_accept M HV _ _ _ _ _ _ E W F
      (plan_live_sem M HV C E0 hp E W F hE hRank n T i hi S P hS hP hB hStep live)
  · intro hfr
    have hf := frozen_all_bits M HV (fun _=>F) C q n T S P _ _ rfl hfr (Or.inr ⟨i,hS⟩) ⟨i,hShape⟩ hP hStep
    simp only [all,imp,lt,sameBit,iff,bit,free,dynBase,dynRankSize,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,
      dynQ,dynB,dynN,dynT,dynK,add,mul,zero,one,succ,numeral,Eval,evalTerm,push,ATGPaperIIINativeShape.env5,strings,
      tapes,evalNatTerm_generic,if_true,if_false,Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
      show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
      show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
      show (2:Nat)*2=4 by decide]
    intro j _ hj
    exact ⟨(hf j hj).mp,(hf j hj).mpr⟩

end ATGPaperIIINativeDynamicChecker

namespace ATGPaperIIINativeDynamicChecker
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector ATGPaperIIINativePlan
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativeFieldExact ATGPaperIIINativeShape
open ATGPaperIIINativePackedProject ATGPaperIIINativePackedLocal

set_option linter.unusedSimpArgs false

theorem row_substitute (M : Model) (q b n T i : M.Num) (E W F : M.Str) (p : Formula) :
    Eval M (push i (env q b n T)) (strings E W F)
      (subBound (fun j=>if 4≤j then .var 0 else .var (j+1)) id p) ↔
    Eval M (ATGPaperIIINativeShape.env5 q b n T i) (strings E W F) p := by
  rw [eval_subBound]
  have hn : subNEnv M (push i (env q b n T)) (strings E W F)
      (fun j=>if 4≤j then .var 0 else .var (j+1))=ATGPaperIIINativeShape.env5 q b n T i := by
    funext j
    by_cases h:4≤j
    · have hn : j≠0 ∧ j≠1 ∧ j≠2 ∧ j≠3 := by omega
      simp [subNEnv,h,evalTerm,push,ATGPaperIIINativeShape.env5,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2]
    · have H : j=0∨j=1∨j=2∨j=3 := by omega
      rcases H with rfl|rfl|rfl|rfl <;> rfl
  rw [hn]; rfl

theorem shape_bind_formula :
    subBound (fun j=>if 4≤j then .var 0 else .var (j+1)) id (dynShape .search (free 4) 0) =
      dynShape .search (fun d=>.var (d-1)) 1 := rfl

theorem step_bind_formula :
    subBound (fun j=>if 4≤j then .var 0 else .var (j+1)) id (dynStep .search (free 4) 0) =
      dynStep .search (fun d=>.var (d-1)) 1 := rfl

/-- The original full bounded dynamic checker, including every chronological
    live/frozen step, is now satisfied by a true MCVP-generated history. -/
theorem TV0_native_dynamic (M : Model) (HV : Satisfies M V0.Axiom) (hTV : Satisfies M TV0Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (E F : M.Str) (hE : FixedBits M E E0) (n T : M.Num)
    (hFlen : M.length F=suc M n) (hFmark : M.bit n F) :
    ∃ W,RankBits M W C.q ∧ M.le (nv M ((C.q+2)*width C.q)) (M.length W) ∧
      Eval M (env (nv M C.q) (nv M (width C.q)) n T) (strings E W F) (dynamicBodyFormula .search) := by
  let q:=nv M C.q
  let b:=nv M (width C.q)
  let BF:=basic_facts M HV (fun _=>F)
  obtain ⟨W,hL,hMark,hRank,hShape,hInit,hStep⟩ := TV0_native_packed_local M HV hTV C E0 hp n T F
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
#print axioms ATGPaperIIINativeDynamicChecker.live_substitute
#print axioms ATGPaperIIINativeDynamicChecker.init_accept
#print axioms ATGPaperIIINativeDynamicChecker.live_bind_formula
#print axioms ATGPaperIIINativeDynamicChecker.step_accept
#print axioms ATGPaperIIINativeDynamicChecker.row_substitute
#print axioms ATGPaperIIINativeDynamicChecker.shape_bind_formula
#print axioms ATGPaperIIINativeDynamicChecker.step_bind_formula
#print axioms ATGPaperIIINativeDynamicChecker.TV0_native_dynamic
