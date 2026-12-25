import PaperIIIGenericScanRank
import PaperITransitionProof

namespace ATGPaperIIIGenericScanRows
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIGenericScanRank

def env {M : Model} (q b n T : M.Num) : NEnv M :=
  fun i=>if i=0 then q else if i=1 then b else if i=2 then n else T

def strings {M : Model} (E W F : M.Str) : SEnv M := fun i=>if i=0 then E else if i=1 then W else F

def rankSizeM (M : Model) (q b : M.Num) := M.mul (M.add q (nv M 2)) b
def headBaseM (M : Model) (q n : M.Num) := M.add (M.add q (nv M 2)) (M.add n (nv M 2))
def rowSizeM (M : Model) (q n T : M.Num) :=
  M.add (M.add (M.add (headBaseM M q n) (M.mul (nv M 2) (suc M T)))
    (M.mul (nv M 4) (suc M T))) (M.mul (nv M 2) (suc M T))
def baseM (M : Model) (q b n T t : M.Num) := M.add (rankSizeM M q b) (M.mul t (rowSizeM M q n T))
def stateAt (M : Model) (q b n T : M.Num) (W : M.Str) (t c : M.Num) :=
  M.bit (M.add (baseM M q b n T t) c) W
def inputAt (M : Model) (q b n T : M.Num) (W : M.Str) (t h : M.Num) :=
  M.bit (M.add (baseM M q b n T t) (M.add (M.add q (nv M 2)) h)) W
def codeRowM (M : Model) (q b r : M.Num) := M.add (suc M q) (M.mul r (M.add b (nv M 12)))
def scanRowM (M : Model) (c a u v : M.Num) :=
  M.add (M.mul c (nv M 36)) (M.add (M.mul (nv M 3) (M.add (M.mul (nv M 3) a) u)) v)
def actionM (M : Model) (q b r : M.Num) :=
  M.add (codeRowM M q b r) (M.add b (M.mul (nv M 2) (nv M 2)))

def symbolM (M : Model) (n : M.Num) (F : M.Str) (h a : M.Num) : Prop :=
  (h=M.zero ∧ a=M.zero) ∨ (h=suc M n ∧ a=nv M 3) ∨
    ∃ j,M.le j n ∧ strict M j n ∧ h=suc M j ∧
      ((¬M.bit j F ∧ a=M.one) ∨ (M.bit j F ∧ a=nv M 2))
def pairM (M : Model) (E : M.Str) (j a : M.Num) : Prop :=
  (a=M.zero ∧ ¬M.bit j E ∧ ¬M.bit (suc M j) E) ∨
  (a=M.one ∧ ¬M.bit j E ∧ M.bit (suc M j) E) ∨
  (a=nv M 2 ∧ M.bit j E ∧ ¬M.bit (suc M j) E)
def inputMoveM (M : Model) (old new act limit : M.Num) : Prop :=
  (act=M.zero ∧ ((old=M.zero ∧ new=M.zero) ∨ old=suc M new)) ∨
    (act=M.one ∧ old=new) ∨
    (act=nv M 2 ∧ ((old=limit ∧ new=old) ∨ (strict M old limit ∧ new=suc M old)))

/-- Projection of the literal live clause; work tape/output evidence remains
    present in the original formula but is not needed for this projection. -/
def LiveView (M : Model) (q b n T : M.Num) (E W F : M.Str) (i c : M.Num) : Prop :=
  ∃ h,M.le h (suc M n) ∧ inputAt M q b n T W i h ∧
    ∃ a,M.le a (nv M 3) ∧ symbolM M n F h a ∧
      ∃ u,M.le u (nv M 2) ∧ ∃ v,M.le v (nv M 2) ∧
        ∃ c',M.le c' (suc M q) ∧ stateAt M q b n T W (suc M i) c' ∧
          (∀ j,strict M j b→
            (M.bit (M.add (codeRowM M q b (scanRowM M c a u v)) j) E ↔ M.bit (M.add (M.mul c' b) j) W)) ∧
          ∃ act,M.le act (nv M 2) ∧ pairM M E (actionM M q b (scanRowM M c a u v)) act ∧
            ∃ h',M.le h' (suc M n) ∧ inputAt M q b n T W (suc M i) h' ∧
              inputMoveM M h h' act (suc M n)

structure RowsView (M : Model) (q b n T : M.Num) (E W F : M.Str) : Prop where
  initState : stateAt M q b n T W M.zero M.zero
  initHead : inputAt M q b n T W M.zero M.zero
  stateHot : ∀ i,M.le i T→∃ c,M.le c (suc M q) ∧
    ∀ j,M.le j (suc M q)→(stateAt M q b n T W i j ↔ j=c)
  inputHot : ∀ i,M.le i T→∃ h,M.le h (suc M n) ∧
    ∀ j,M.le j (suc M n)→(inputAt M q b n T W i j ↔ j=h)
  live : ∀ i,strict M i T→∀ c,strict M c q→stateAt M q b n T W i c→LiveView M q b n T E W F i c

set_option maxHeartbeats 3000000 in
theorem dynamic_rows_view (M : Model) (HV : Satisfies M V0.Axiom) (q b n T : M.Num)
    (E W F : M.Str) (H : Eval M (env q b n T) (strings E W F) (dynamicBodyFormula .search)) :
    RowsView M q b n T E W F := by
  let A := basic_facts M HV (strings E W F)
  simp only [dynamicBodyFormula,dynInitial,dynShape,hotExists,hotAccess,dynStep,dynLiveStep,
    dynInputSymbol,dynNextState,dynNextInput,inputMoveRelation,leftMove,twoBitValue,
    withDigits,dynScanRow,dynAction,dynCodeRow,dynState,dynIn,dynBase,dynRankSize,
    dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynK,dynQ,dynB,dynN,dynT,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,imp,iff,
    all,existsN,free,eq,le,lt,bit,len,add,mul,zero,one,succ,numeral,Eval,evalTerm,push,
    evalNatTerm_generic,env,strings,tapes,fields,scans,List.foldl_cons,List.foldl_nil,
    if_true,if_false,Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,show (2:Nat)*2=4 by decide,show (2:Nat)*6=12 by decide,show (4:Nat)*3^2=36 by decide,rankAddr] at H
  obtain ⟨_,_,_,_,hinit,hshape,hstep⟩ := H
  have hbase (i : M.Num) : M.add (M.mul (M.add q (nv M 2)) b)
      (M.mul i (rowSizeM M q n T)) = baseM M q b n T i := rfl
  refine ⟨hinit.1,hinit.2.1,?_,?_,?_⟩
  · intro i hi
    obtain ⟨c,hc,_,hc'⟩ := (hshape i hi).1
    refine ⟨c,hc,?_⟩
    intro j hj
    have hh := hc' j hj
    -- hotAccess adds a literal zero offset before the queried coordinate
    simpa only [stateAt,baseM,rankSizeM,rowSizeM,headBaseM,suc,nv,A.B3,iff_iff_implies_and_implies] using hh
  · intro i hi
    obtain ⟨h,hh,_,hh'⟩ := (hshape i hi).2.1
    refine ⟨h,hh,?_⟩
    intro j hj
    have hv := hh' j hj
    -- hotAccess starts at the zero input-coordinate base
    simpa only [inputAt,baseM,rankSizeM,rowSizeM,headBaseM,suc,nv,A.B3,
      add_assoc A HV (strings E W F),iff_iff_implies_and_implies] using hv
  · intro i hi c hc hC
    obtain ⟨d,hd,hd',hlive,_⟩ := hstep i hi.1 hi
    obtain ⟨e,_,he⟩ := (show ∃ e,M.le e (suc M q) ∧
      ∀ j,M.le j (suc M q)→(stateAt M q b n T W i j ↔ j=e) from by
        obtain ⟨e,he,_,he'⟩ := (hshape i hi.1).1
        refine ⟨e,he,?_⟩
        intro j hj
        have h := he' j hj
        simpa only [stateAt,baseM,rankSizeM,rowSizeM,headBaseM,suc,nv,A.B3,iff_iff_implies_and_implies] using h)
    have hec := (he c (le_suc A _ _ hc.1)).mp hC
    have hed := (he d hd).mp hd'
    have heq := hed.trans hec.symm
    rw [heq] at hlive
    obtain ⟨h,hh,hbit,a,ha,has,u,hu,v,hv,hrest⟩ := hlive hc
    obtain ⟨hread,hstate,hinput,hwork,hout⟩ := hrest
    obtain ⟨c',hc',hC',hcode⟩ := hstate
    obtain ⟨act,hact,hpair,new,hnew,hnewbit,hmv⟩ := hinput
    refine ⟨h,hh,hbit,a,ha,has,u,hu,v,hv,c',hc',hC',?_,act,hact,hpair,new,hnew,hnewbit,hmv⟩
    intro j hj
    have h := hcode j hj.1 hj
    exact ⟨h.1,h.2⟩

end ATGPaperIIIGenericScanRows
#print axioms ATGPaperIIIGenericScanRows.dynamic_rows_view
