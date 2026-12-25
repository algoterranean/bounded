import PaperIHardZeroTrace
import PaperIHardActualAppointments

/-! Single actual bounded comprehension for the marked trace at time
zero, with variable rank/header, generated from numerical exponent graph. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalAmbient
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.CoordinateResourcePrograms (getS getN getNS getSS numEnv strEnv Value)
open ATG.CanonicalStrings ATG.NonstandardStrings ATG.NonstandardArithmetic Filter
open ATG.BoundedSelectorEval
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def zeroRankArea : E := mul (add (free 1) (numeral 2)) (free 2)
def zeroHeadBase : E := add (add zeroRankArea (add (free 1) (numeral 2))) (add (free 3) (numeral 2))
def zeroTailBody : Formula :=
  let x:=free 0
  (NativeFormula.or (eq x zeroRankArea)
    (NativeFormula.or (eq x (add zeroRankArea (add (free 1) (numeral 2))))
      (NativeFormula.or (eq x zeroHeadBase) (NativeFormula.or (eq x (succ zeroHeadBase))
        (NativeFormula.or (eq x (add zeroHeadBase (numeral 6))) (eq x (add zeroHeadBase (numeral 8)))))))) 0

def zeroBitBody : Formula :=
  .or (subBound (fun i=>.var (min i 2)) id rankBitBody) zeroTailBody

def zeroNumEnv (q b n : Nat) : NEnv listModel := fun i=>if i=0 then q else if i=1 then b else if i=2 then n else listModel.zero

theorem zeroBitBody_standard (q n x : Nat) (s : SEnv listModel) :
    Eval listModel (push x (zeroNumEnv q (width q) n)) s zeroBitBody↔(zeroWord q n).getD x false=true := by
  unfold zeroBitBody
  simp only [Eval,eval_subBound]
  have hn : subNEnv listModel (push x (zeroNumEnv q (width q) n)) s (fun i=>.var (min i 2))=
        push x (fun j=>if j=0 then q else width q) := by
    funext j
    by_cases hj:j<2
    · interval_cases j <;> rfl
    · simp only [subNEnv,evalTerm,Nat.min_eq_right (by omega : (2 : Nat) ≤ j)]
      change (show Nat from width q)= (push x (fun j=>if j=0 then q else width q) : NEnv listModel) j
      cases j with
      | zero=>omega
      | succ j=>simp [push,show j≠0 by omega]
  have hs : subSEnv listModel s id=s := rfl
  rw [hn,hs,rankBody_standard]
  rw [zeroWord_bit]
  have hr : (∃ i≤q+1,∃ j<width q,x=i*width q+j∧
      (∃ e≤width q,e+j+1=width q∧∃ p≤q+1,p=2^e∧∃ d ≤ i,∃ r ≤ p,r<p∧i=(2*d+1)*p+r))↔
      ∃ i≤q+1,∃ j<width q,x=i*width q+j∧(beBits (width q) i).getD j false=true := by
    constructor
    · rintro ⟨i,hi,j,hj,hx,h⟩
      exact ⟨i,hi,j,hj,hx,(rankBit_sem q _ i j hj rfl hi).mp h⟩
    · rintro ⟨i,hi,j,hj,hx,h⟩
      exact ⟨i,hi,j,hj,hx,(rankBit_sem q _ i j hj rfl hi).mpr h⟩
  rw [hr]
  apply or_congr Iff.rfl
  simp only [zeroTailBody,zeroRankArea,zeroHeadBase,NativeFormula.or,eq,add,mul,free,numeral,succ,NativeFormula.one,
    Eval,evalTerm,push,zeroNumEnv,listModel,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide]
  change (x=(q+2)*width q∨x=(q+2)*width q+(q+2)∨
    x=(q+2)*width q+(q+2)+(n+2)∨x=(q+2)*width q+(q+2)+(n+2)+1∨
    x=(q+2)*width q+(q+2)+(n+2)+6∨x=(q+2)*width q+(q+2)+(n+2)+8)↔_
  simp only [Nat.add_assoc]
  

def numeralProg : Nat→AProgram
  | 0=>.zero
  | n+1=>.add (numeralProg n) .one

theorem numeralProg_run (G : AdviceSeed) (i k : Nat) : nr G (numeralProg k) i=k := by
  induction k with
  | zero=>rfl
  | succ k ih=>change nr G (numeralProg k) i+1=_;rw [ih]

def zeroProg (q b n : AProgram) : AProgram :=
  .comp zeroBitBody (.consN q (.consN b (.consN n .nilN))) .nilS
    (.add (.add (.add (.mul (.add q (numeralProg 2)) b) (.add q (numeralProg 2))) (.add n (numeralProg 2))) (numeralProg 9))

theorem zeroProg_run (G : AdviceSeed) (q b n : AProgram) (i : Nat)
    (hb:nr G b i=width (nr G q i)) :
    sr G (zeroProg q b n) i=zeroWord (nr G q i) (nr G n i) := by
  let Q:=nr G q i
  let N:=nr G n i
  let B:=(Q+2)*width Q+Q+2+(N+2)+8+1
  have hB:B=(zeroWord Q N).length := (zeroWord_length Q N).symm
  change trim (comp zeroBitBody
    (numEnv (Value.nums [Q,nr G b i,N])) (strEnv (Value.strs []))
    ((Q+nr G (numeralProg 2) i)*nr G b i+(Q+nr G (numeralProg 2) i)+(N+nr G (numeralProg 2) i)+nr G (numeralProg 9) i))=_
  rw [hb,numeralProg_run,numeralProg_run]
  have he:(Q+2)*width Q+(Q+2)+(N+2)+9=B := by unfold B;omega
  rw [he]
  apply canon_ext (trim_canon _) (Or.inr (by simp [zeroWord,mark]))
  intro j
  rw [trim_bit]
  by_cases hj:j<B
  · have hh:=comp_bit zeroBitBody (numEnv (Value.nums [Q,width Q,N])) (strEnv (Value.strs [])) B j hj
    change raw.bit j _↔_
    rw [hh]
    have hn:numEnv (Value.nums [Q,width Q,N])=zeroNumEnv Q (width Q) N := by
      -- Only the three free numerical parameters are used. The compiler
      -- list environment defaults to zero, so rebase the unused tail.
      funext i
      by_cases hi:i<3
      · interval_cases i <;> rfl
      · have hi' : ([Q,width Q,N] : List Nat).length ≤ i := by simp;omega
        simp [numEnv,getNS,zeroNumEnv,List.getD_eq_getElem?_getD,List.getElem?_eq_none hi',
          show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,listModel]
    rw [hn]
    exact zeroBitBody_standard Q N j _
  · have hl:=comp_length zeroBitBody (numEnv (Value.nums [Q,width Q,N])) (strEnv (Value.strs [])) B
    exact ⟨fun h=>(hj (hl ▸ rawBit_lt h)).elim,fun h=>(hj (hB.symm ▸ rawBit_lt h)).elim⟩

#print axioms zeroBitBody_standard
#print axioms numeralProg_run
#print axioms zeroProg_run
end
end PaperI.HardNative
