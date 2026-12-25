import GuardedAdviceTerminalPullback
import PaperIPrefixStandard

/-! Exact bounded acquisition specifications and coordinate transport for
the genuine descriptor-table and raw-emission formulas. -/
namespace ATG.GuardedModuloCompiler
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdviceSeedModel ATG.GuardedAdviceModClosure
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixAcquire PaperI.PrefixRecord
open PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixAssignment
open PaperI.PrefixBudget PaperI.PrefixStandard PaperI.PrefixVerifier
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModSyntax ATGPaperIIIModTheory
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def acqSpec (p : Formula) (b : NTerm) : Formula :=
  .and (.eq (.length 0) (subTerm NTerm.var Nat.succ b))
    (.allLE (.length 0) (.implies (.not (.eq (.var 0) (.length 0)))
      (.and (.implies (.bit (.var 0) 0) (subBound NTerm.var Nat.succ p))
            (.implies (subBound NTerm.var Nat.succ p) (.bit (.var 0) 0)))))

theorem acqSpec_sem (M : Model) (p : Formula) (b : NTerm) (n : NEnv M) (s : SEnv M) (Z : M.Str) :
    Eval M n (push Z s) (acqSpec p b) ↔
    M.length Z=evalTerm M n s b ∧
      ∀ j,strict M j (evalTerm M n s b)→(M.bit j Z↔Eval M (push j n) s p) := by
  have ht : subSEnv M (push Z s) Nat.succ=s := by funext i; rfl
  have hn (a : NEnv M) : subNEnv M a (push Z s) NTerm.var=a := rfl
  simp only [acqSpec,Eval,evalTerm,eval_subTerm,eval_subBound,ht,hn,push]
  constructor
  · rintro ⟨h,hb⟩
    refine ⟨h,?_⟩
    intro j hj
    have hh:=hb j (h.symm ▸ hj.1) (fun he=>hj.2 (he.trans h))
    exact ⟨hh.1,hh.2⟩
  · rintro ⟨h,hb⟩
    refine ⟨h,?_⟩
    intro j hj hne
    have hh:=hb j ⟨h ▸ hj,fun he=>hne (he.trans h.symm)⟩
    exact ⟨hh.mp,hh.mpr⟩

theorem acq_coordinates (G : AdviceSeed) (p : Formula) (b : NTerm)
    (n : NEnv (hull G)) (s : SEnv (hull G)) (Z : (hull G).Str)
    (nr' : NR) (sr' : SR) (hn : Nrep nr'=(emb G).nImage n) (hs : Srep sr'=(emb G).sImage s)
    (h : Eval (hull G) n (push Z s) (acqSpec p b)) :
    ∀ᶠ i in (U : Filter Nat), Eval stdModel (natAt nr' i)
      (push (sr G (sName G Z) i) (strAt sr' i)) (acqSpec p b) := by
  have he:=(actual_absolute G _ _ _).mp h
  let S : SR:=push (sr G (sName G Z)) sr'
  have hS : Srep S=(emb G).sImage (push Z s) := by
    funext j
    cases j with
    | zero=>exact sName_den G Z
    | succ j=>exact congrFun hs j
  rw [←hn,←hS,bounded_los] at he
  apply he.mono
  intro i hi
  have heq : strAt S i=push (sr G (sName G Z) i) (strAt sr' i) := by
    funext j; cases j <;> rfl
  rwa [heq] at hi

theorem acquisition_unique (p : Formula) (b : NTerm) (n : NEnv stdModel) (s : SEnv stdModel)
    (Z Z' : List Bool) (hZ : Canon Z) (hZ' : Canon Z')
    (h : Eval stdModel n (push Z s) (acqSpec p b))
    (h' : Eval stdModel n (push Z' s) (acqSpec p b)) : Z=Z' := by
  obtain ⟨hl,hb⟩:=(acqSpec_sem stdModel p b n s Z).mp h
  obtain ⟨hl',hb'⟩:=(acqSpec_sem stdModel p b n s Z').mp h'
  apply canon_ext hZ hZ'
  intro j
  by_cases hj:j<Z.length
  · have hh : strict stdModel j (evalTerm stdModel n s b) := by
      change j≤_ ∧ j≠_
      rw [←hl]
      change j≤Z.length ∧ j≠Z.length
      exact ⟨by omega,by omega⟩
    exact (hb j hh).trans (hb' j hh).symm
  · exact ⟨fun h=>False.elim (hj (rawBit_lt h)), fun h=>False.elim (hj (by
      have h1:=rawBit_lt h
      change Z.length=_ at hl
      change Z'.length=_ at hl'
      omega))⟩

def tableBody (q : Nat) : Formula :=
  acquireBitRel (formulaDepth (modFormula q)) (modFormula q) nativeν (free 5) (free 6) (free 7) (free 8) (free 0) 0
def tableBound (q : Nat) : NTerm :=
  .add (tableMarker (free 4) (free 5) (free 7) (formulaDepth (modFormula q)) 0) .one

def cpNat (m : Nat) : NTerm := natTerm m
def cpPow (t : NTerm) : Nat→NTerm
  | 0=>.one
  | k+1=>.mul (cpPow t k) t

def cpW (q : Nat) : NTerm := .add (.mul (.add (.var 0) .one) (cpNat q)) .one
def cpS (q : Nat) : NTerm := .add (.add (.add (cpNat 2) (.var 0)) (cpW q)) (.length 0)
def cpB (q : Nat) : NTerm := cpPow (cpS q) (fanDegree (modFormula q))
def cpSpan (q : Nat) : NTerm := cpPow (.add (cpB q) .one) (formulaDepth (modFormula q))
def cpU (q : Nat) : NTerm := .add (.add (.add (cpW q) (cpSpan q)) (cpB q)) (cpNat 8)
def cpName (q : Nat) : NTerm := .add (.add (cpU q) (cpNat 2)) (.mul (cpU q) (cpU q))
def cpL (q : Nat) : NTerm :=
  .add (.add (.add (cpNat 5) (cpName q))
    (.add (.mul (cpU q) (.add (cpName q) (cpNat 3)))
      (.mul (cpU q) (.mul (cpU q) (cpU q))))) (cpNat 6)
def cpD (q : Nat) : NTerm := .add (.add (cpL q) (cpName q)) (cpU q)
def cpRows (q : Nat) : NTerm :=
  .add (.mul (cpSpan q) (.add (cpB q) (cpNat 2))) (cpNat 2)

def cpArgs (q : Nat) (j : Nat) : NTerm :=
  if j<4 then .var 0 else if j=4 then cpW q else if j=5 then cpB q else if j=6 then cpL q else cpD q
def epArgs (q : Nat) (j : Nat) : NTerm :=
  if j=0 then cpRows q else if j=1 then cpL q else cpD q

def modelArgs (M : Model) (q : Nat) (t : M.Num) (s : SEnv M) : NEnv M :=
  fun j=>evalTerm M (fun _=>t) s (cpArgs q j)
def emitArgs (M : Model) (q : Nat) (t : M.Num) (s : SEnv M) : NEnv M :=
  fun j=>evalTerm M (fun _=>t) s (epArgs q j)

theorem cpNat_eval (M : Model) (n : NEnv M) (s : SEnv M) (m : Nat) :
    evalTerm M n s (cpNat m)=nv M m := by
  induction m with
  | zero=>rfl
  | succ m ih=>change M.add (evalTerm M n s (cpNat m)) M.one=_
               rw [ih];rfl

theorem cpPow_eval (M : Model) (n : NEnv M) (s : SEnv M) (v : NTerm) (d : Nat) :
    evalTerm M n s (cpPow v d)=mpow M (evalTerm M n s v) d := by
  induction d with
  | zero=>rfl
  | succ d ih=>change M.mul (evalTerm M n s (cpPow v d)) _=_
               rw [ih];rfl

theorem cpW_eval (M : Model) (q : Nat) (t : M.Num) (s : SEnv M) :
    evalTerm M (fun _=>t) s (cpW q)=suc M (M.mul (suc M t) (nv M q)) := by
  simp only [cpW,evalTerm,cpNat_eval,suc]

theorem cpEval_common (M : Model) (q : Nat) (t : M.Num) (s : SEnv M) :
    let n := modelArgs M q t s
    let e := emitArgs M q t s
    let W:=evalTerm M (fun _=>t) s (cpW q)
    let S:=evalTerm M (fun _=>t) s (cpS q)
    let B:=mpow M S (fanDegree (modFormula q))
    let d:=formulaDepth (modFormula q)
    n 0=t ∧ n 1=t ∧ n 2=t ∧ n 3=t ∧ n 4=W ∧ n 5=B ∧
    n 6=commonLen M (commonU M W B d) ∧ n 7=commonD M (commonU M W B d) ∧
    e 0=rowsI M B d ∧ e 1=n 6 ∧ e 2=n 7 := by
  dsimp only
  simp only [modelArgs,emitArgs,cpArgs,epArgs]
  norm_num only [Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false]
  simp only [cpL,cpD,cpName,cpU,cpSpan,cpRows,cpB,
    evalTerm,cpNat_eval,cpPow_eval,commonD,commonLen,commonU,commonName,mspan,suc,
    recordBodyI,prefixBoundI,rowsI,realRowsI]
  all_goals trivial

theorem arg_coordinates (G : AdviceSeed) (q : Nat) (t : (hull G).Num)
    (s : SEnv (hull G)) (S : SR) (hS : Srep S=(emb G).sImage s) :
    Nrep (fun j i=>modelArgs stdModel q (nr G (nName G t) i) (strAt S i) j)
      =(emb G).nImage (modelArgs (hull G) q t s) ∧
    Nrep (fun j i=>emitArgs stdModel q (nr G (nName G t) i) (strAt S i) j)
      =(emb G).nImage (emitArgs (hull G) q t s) := by
  have hn : Nrep (fun _=>nr G (nName G t))=(emb G).nImage (fun _=>t) := by
    funext j;exact nName_den G t
  constructor <;> funext j
  · change ofSeq _=(emb G).num (evalTerm (hull G) _ _ (cpArgs q j))
    rw [(emb G).term_preservation,←hn,←hS,eval_term_seq];rfl
  · change ofSeq _=(emb G).num (evalTerm (hull G) _ _ (epArgs q j))
    rw [(emb G).term_preservation,←hn,←hS,eval_term_seq];rfl

#print axioms acqSpec_sem
#print axioms acq_coordinates
#print axioms acquisition_unique
#print axioms cpNat_eval
#print axioms cpPow_eval
#print axioms cpW_eval
#print axioms cpEval_common
#print axioms arg_coordinates
end
end ATG.GuardedModuloCompiler
