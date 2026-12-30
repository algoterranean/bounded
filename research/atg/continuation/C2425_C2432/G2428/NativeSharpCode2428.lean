import BinaryPVCompare
import BinaryPVBoundedInduction


/-! Exact formed binary numeric search over the bit length of a supplied
clock, never its potentially exponential numeric value. Intrinsic
Boolean code compilation for the published sharply bounded fragment. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
namespace ATG.NativeSharpCode2428
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration
open ATG.BinaryPVOpenInduction ATG.BinaryPVFOL ATG.BinaryPVBoundedInduction
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVNamedPower ATG.BinaryPVCut

noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
def boolNum (p:Prop):Nat:=(@decide p (Classical.propDecidable _)).toNat
theorem boolNum_if (p:Prop):boolNum p=if p then 1 else 0:=by by_cases h:p <;>simp [boolNum,h]
theorem boolNum_true (p:Prop):boolNum p=1↔p:=by rw [boolNum_if];split <;>simp_all
theorem boolNum_false (p:Prop):boolNum p=0↔¬p:=by rw [boolNum_if];split <;>simp_all
theorem boolNum_le (p:Prop):boolNum p≤1:=by rw [boolNum_if];split <;>omega

def testOpen {n:Nat}:OpenFormula n→Term n
  | .falsum=>z
  | .eq a b=>eqT a b
  | .le a b=>leT a b
  | .not p=>notT (testOpen p)
  | .and p q=>andT (testOpen p) (testOpen q)
  | .or p q=>orT (testOpen p) (testOpen q)
  | .imp p q=>impT (testOpen p) (testOpen q)

theorem testOpen_exact {n:Nat}(p:OpenFormula n)(x:Args n):
    evalTerm (testOpen p) x=boolNum (standardEval x p):=by
  induction p with
  | falsum=>simp [testOpen,z,evalTerm,evalCode,boolNum_if,standardEval]
  | eq a b=>
    change evalCode eqCode (fun j=>evalTerm (![a,b] j) x)=_
    rw [eval_vec2,eq_exact,boolNum_if]
    simp only [standardEval]
    split <;> simp_all
  | le a b=>
    change evalCode leCode (fun j=>evalTerm (![a,b] j) x)=_
    rw [eval_vec2,le_exact,boolNum_if]
    simp only [standardEval]
    split <;> simp_all
  | not p hp=>
    change evalCode notCode (fun _=>evalTerm (testOpen p) x)=_
    rw [not_exact,hp,boolNum_if]
    by_cases h:standardEval x p <;> simp [h,boolNum_if,standardEval]
  | and p q hp hq=>
    change evalTerm (testOpen p) x*evalTerm (testOpen q) x=_
    rw [hp,hq]
    by_cases h:standardEval x p <;> by_cases hq':standardEval x q <;>
      simp [boolNum_if,h,hq',standardEval]
  | or p q hp hq=>
    change evalCode nzCode (fun _=>evalTerm (testOpen p) x+evalTerm (testOpen q) x)=_
    rw [nz_exact,hp,hq]
    by_cases h:standardEval x p <;> by_cases hq':standardEval x q <;>
      simp [boolNum_if,h,hq',standardEval]
  | imp p q hp hq=>
    change evalCode nzCode (fun _=>evalCode notCode (fun _=>evalTerm (testOpen p) x)+evalTerm (testOpen q) x)=_
    rw [nz_exact,not_exact,hp,hq]
    by_cases h:standardEval x p <;> by_cases hq':standardEval x q <;>
      simp [boolNum_if,h,hq',standardEval]

/-- First-match sentinel j+1, with 0 reserved for no earlier match. -/
def selectStep {n:Nat}(p:Code (n+1)):Code (n+2):=
  .compose (chooseT (.var 0) (.var 0)
    (chooseT (.app p (fun j=>.var j.succ)) (succ (.var 1)) z))
def selectRaw {n:Nat}(p:Code (n+1)):Code (n+1):=
  iterCode (.compose z) (selectStep p) (.compose (len (.var 0)))
def selectStage {n:Nat}(p:Code (n+1))(x:Args n)(j:Nat):Nat:=
  stage (.compose z) (selectStep p) x j

theorem selectStep_exact {n:Nat}(p:Code (n+1))(s j:Nat)(x:Args n):
    evalCode (selectStep p) (stepArgs s j x)=
      if s=0 then if evalCode p (push j x)=0 then 0 else j+1 else s :=by
  change evalCode chooseCode (fun i=>evalTerm (![.var 0,.var 0,
    chooseT (.app p (fun k=>.var k.succ)) (succ (.var 1)) z] i) (stepArgs s j x))=_
  rw [eval_vec3,choose_exact]
  change (if s=0 then evalCode chooseCode (fun i=>evalTerm
    (![.app p (fun k=>.var k.succ),succ (.var 1),z] i) (stepArgs s j x)) else s)=_
  rw [eval_vec3,choose_exact]
  rfl

theorem selectStage_spec {n:Nat}(p:Code (n+1))(x:Args n)(k:Nat):
    selectStage p x k≤k ∧
      (selectStage p x k=0↔¬∃ j<k,evalCode p (push j x)≠0) ∧
      (selectStage p x k≠0→evalCode p (push (selectStage p x k-1) x)≠0):=by
  induction k with
  | zero=>simp [selectStage,stage,evalCode,evalTerm,z]
  | succ k ih=>
    have hstep:selectStage p x (k+1)=if selectStage p x k=0 then
      if evalCode p (push k x)=0 then 0 else k+1 else selectStage p x k:=selectStep_exact p _ _ _
    rw [hstep]
    by_cases h:selectStage p x k=0
    · rw [if_pos h]
      have hn:¬∃ j<k,evalCode p (push j x)≠0:=ih.2.1.mp h
      by_cases he:evalCode p (push k x)=0
      · rw [if_pos he]
        refine ⟨Nat.zero_le _,?_ ,by simp⟩
        simp only [true_iff]
        rintro ⟨j,hj,hP⟩
        by_cases hjk:j=k
        · subst j;exact hP he
        · exact hn ⟨j,by omega,hP⟩
      · rw [if_neg he]
        exact ⟨le_rfl,⟨by omega,fun hno=>False.elim (hno ⟨k,by omega,he⟩)⟩,by simpa using he⟩
    · rw [if_neg h]
      refine ⟨by omega,⟨by simp [h],fun hn=>?_⟩,ih.2.2⟩
      exact False.elim (h (ih.2.1.mpr (fun ⟨j,hj,hp⟩=>hn ⟨j,by omega,hp⟩)))

theorem selectRaw_exact {n:Nat}(p:Code (n+1))(x:Args n)(c:Nat):
    evalCode (selectRaw p) (push c x)=selectStage p x c.size:=by
  apply iter_eval
  intro d
  exact (selectStage_spec p x d.size).1

def searchTerm {n:Nat}(p:Code (n+1))(clock:Term n):Term n:=
  .app (selectRaw p) (Fin.cases clock Term.var)
theorem searchTerm_exact {n:Nat}(p:Code (n+1))(clock:Term n)(x:Args n):
    evalTerm (searchTerm p clock) x=selectStage p x (evalTerm clock x).size:=by
  change evalCode (selectRaw p) (fun j=>evalTerm (Fin.cases clock Term.var j) x)=_
  have h:(fun j=>evalTerm (Fin.cases clock Term.var j) x)=push (evalTerm clock x) x:=by
    funext j;cases j using Fin.cases <;> rfl
  rw [h,selectRaw_exact]

def inclusiveClock {n:Nat}(t:Term n):Term n:=.app clockAdd ![t,one]
theorem inclusiveClock_exact {n:Nat}(t:Term n)(x:Args n):
    (evalTerm (inclusiveClock t) x).size=(evalTerm t x).size+1:=by
  change (evalCode clockAdd (fun j=>evalTerm (![t,one] j) x)).size=_
  rw [eval_vec2,clockAdd_exact]
  exact congrArg ((evalTerm t x).size + ·) Nat.size_one

/-- The sharply bounded syntax uses j ≤ |t|. Ordinary BForm is not
silently identified with this restricted class. -/
inductive Sharp : Nat→Type
  | openF {n:Nat}:OpenFormula n→Sharp n
  | not {n:Nat}:Sharp n→Sharp n
  | and {n:Nat}:Sharp n→Sharp n→Sharp n
  | or {n:Nat}:Sharp n→Sharp n→Sharp n
  | imp {n:Nat}:Sharp n→Sharp n→Sharp n
  | someLen {n:Nat}:Term n→Sharp (n+1)→Sharp n
  | allLen {n:Nat}:Term n→Sharp (n+1)→Sharp n

def sharpB : {n:Nat}→Sharp n→BForm n
  | _,.openF p=>.openF p
  | _,.not p=>.not (sharpB p)
  | _,.and p q=>.and (sharpB p) (sharpB q)
  | _,.or p q=>.or (sharpB p) (sharpB q)
  | _,.imp p q=>.imp (sharpB p) (sharpB q)
  | _,.someLen t p=>.someLE (len t) (sharpB p)
  | _,.allLen t p=>.allLE (len t) (sharpB p)

def sharpTest : {n:Nat}→Sharp n→Term n
  | _,.openF p=>testOpen p
  | _,.not p=>notT (sharpTest p)
  | _,.and p q=>andT (sharpTest p) (sharpTest q)
  | _,.or p q=>orT (sharpTest p) (sharpTest q)
  | _,.imp p q=>impT (sharpTest p) (sharpTest q)
  | _,.someLen t p=>nzT (searchTerm (.compose (sharpTest p)) (inclusiveClock t))
  | _,.allLen t p=>notT (searchTerm (.compose (notT (sharpTest p))) (inclusiveClock t))

theorem sharpTest_exact : {n:Nat}→(p:Sharp n)→(x:Args n)→
    evalTerm (sharpTest p) x=boolNum (Holds standardStructure x (bEmbed (sharpB p)))
  | _,.openF p,x=>by
    rw [sharpTest,testOpen_exact,sharpB,bEmbed,standard_open]
  | _,.not p,x=>by
    change evalCode notCode (fun _=>evalTerm (sharpTest p) x)=_
    rw [not_exact,sharpTest_exact]
    by_cases h:Holds standardStructure x (bEmbed (sharpB p)) <;> simp [boolNum_if,h,sharpB,bEmbed,Holds]
  | _,.and p q,x=>by
    change evalTerm (sharpTest p) x*evalTerm (sharpTest q) x=_
    rw [sharpTest_exact,sharpTest_exact]
    by_cases h:Holds standardStructure x (bEmbed (sharpB p)) <;>
      by_cases hq:Holds standardStructure x (bEmbed (sharpB q)) <;> simp [boolNum_if,h,hq,sharpB,bEmbed,Holds]
  | _,.or p q,x=>by
    change evalCode nzCode (fun _=>evalTerm (sharpTest p) x+evalTerm (sharpTest q) x)=_
    rw [nz_exact,sharpTest_exact,sharpTest_exact]
    by_cases h:Holds standardStructure x (bEmbed (sharpB p)) <;>
      by_cases hq:Holds standardStructure x (bEmbed (sharpB q)) <;> simp [boolNum_if,h,hq,sharpB,bEmbed,Holds]
  | _,.imp p q,x=>by
    change evalCode nzCode (fun _=>evalCode notCode (fun _=>evalTerm (sharpTest p) x)+evalTerm (sharpTest q) x)=_
    rw [nz_exact,not_exact,sharpTest_exact,sharpTest_exact]
    by_cases h:Holds standardStructure x (bEmbed (sharpB p)) <;>
      by_cases hq:Holds standardStructure x (bEmbed (sharpB q)) <;> simp [boolNum_if,h,hq,sharpB,bEmbed,Holds]
  | _,.someLen t p,x=>by
    change evalCode nzCode (fun _=>evalTerm (searchTerm (.compose (sharpTest p)) (inclusiveClock t)) x)=_
    rw [nz_exact,searchTerm_exact,inclusiveClock_exact]
    let k:Nat:=(evalTerm t x).size+1
    have hS: selectStage (.compose (sharpTest p)) x k=0↔
        ¬Holds standardStructure x (bEmbed (sharpB (.someLen t p))):=by
      rw [(selectStage_spec _ _ _).2.1]
      change (¬∃ j<k,evalTerm (sharpTest p) (push j x)≠0)↔_
      simp only [sharpTest_exact,sharpB,some_sem,standard_value,evalTerm,evalCode,k]
      change (¬∃ j < (evalTerm t x).size+1, boolNum (Holds standardStructure (push j x) (bEmbed (sharpB p)))≠0) ↔
        ¬∃ j:Nat,j≤(evalTerm t x).size ∧ Holds standardStructure (push j x) (bEmbed (sharpB p))
      constructor
      · intro h ⟨j,hj,hp⟩
        exact h ⟨j,by omega,by simpa [boolNum_if,hp]⟩
      · intro h ⟨j,hj,hp⟩
        exact h ⟨j,by omega,by simpa [boolNum_if] using hp⟩
    by_cases h:Holds standardStructure x (bEmbed (sharpB (.someLen t p))) <;>
      simp [k] at hS ⊢
    · rw [if_neg (fun e=>hS.mp e h),boolNum_if,if_pos h]
    · rw [if_pos (hS.mpr h),boolNum_if,if_neg h]
  | _,.allLen t p,x=>by
    change evalCode notCode (fun _=>evalTerm (searchTerm (.compose (notT (sharpTest p))) (inclusiveClock t)) x)=_
    rw [not_exact,searchTerm_exact,inclusiveClock_exact]
    let k:Nat:=(evalTerm t x).size+1
    have hS: selectStage (.compose (notT (sharpTest p))) x k=0↔
        Holds standardStructure x (bEmbed (sharpB (.allLen t p))):=by
      rw [(selectStage_spec _ _ _).2.1]
      change (¬∃ j<k,evalTerm (notT (sharpTest p)) (push j x)≠0)↔_
      simp only [notT,evalTerm,not_exact,sharpTest_exact,sharpB,all_sem,standard_value,evalCode,k]
      change (¬∃ j < (evalTerm t x).size+1, (if boolNum (Holds standardStructure (push j x) (bEmbed (sharpB p)))=0 then 1 else 0)≠0) ↔
        ∀ j:Nat,j≤(evalTerm t x).size → Holds standardStructure (push j x) (bEmbed (sharpB p))
      constructor
      · intro h j hj
        by_contra hn
        exact h ⟨j,by omega,by simp [boolNum_if,hn]⟩
      · intro h ⟨j,hj,hp⟩
        exact hp (by simp [boolNum_if,h j (by omega)])
    by_cases h:Holds standardStructure x (bEmbed (sharpB (.allLen t p))) <;>
      simp [k] at hS ⊢
    · rw [if_pos (hS.mpr h),boolNum_if,if_pos h]
    · rw [if_neg (fun e=>h (hS.mp e)),boolNum_if,if_neg h]

#print axioms testOpen_exact
#print axioms selectStep_exact
#print axioms selectStage_spec
#print axioms selectRaw_exact
#print axioms searchTerm_exact
#print axioms inclusiveClock_exact
#print axioms sharpTest_exact
end
end ATG.NativeSharpCode2428
