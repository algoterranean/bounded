import GeoSISPVArithmetic1096

/-! Actual intrinsic binary-PV guarded universal loop. Each pass is one
bit of a supplied clock, never one step per value of an unguarded number.
The output is a Boolean magnitude and a too-short clock fails closed. -/
namespace ATG.GeoSISPVForall1097
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut
open ATG.BinaryPVNamedPower
noncomputable section
set_option maxHeartbeats 2000000

def queryP {n:Nat} (p:Code (n+1)) : Term (n+3) :=
  .app p (Fin.cases (.var 1) (fun j=>.var j.succ.succ.succ))

theorem queryP_exact {n:Nat} (p:Code (n+1)) (s j b:Nat) (x:Args n) :
    evalTerm (queryP p) (stepArgs s j (push b x))=evalCode p (push j x) :=by
  change evalCode p _=_
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

def stepAll {n:Nat} (p:Code (n+1)):Code (n+3):=
  .compose (chooseT (leT (succ (.var 1)) (.var 2))
    (mul (.var 0) (nzT (queryP p))) (.var 0))

theorem stepAll_exact {n:Nat} (p:Code (n+1)) (s j b:Nat) (x:Args n) :
    evalCode (stepAll p) (stepArgs s j (push b x))=
      if j<b then if evalCode p (push j x)=0 then 0 else s else s :=by
  change evalCode chooseCode (fun i=>evalTerm
    (![leT (succ (.var 1)) (.var 2),mul (.var 0) (nzT (queryP p)),.var 0] i)
    (stepArgs s j (push b x)))=_
  rw [eval_vec3,choose_exact]
  have hle:evalTerm (leT (succ (.var 1)) (.var 2)) (stepArgs s j (push b x))=
      if j<b then 1 else 0 :=by
    change evalCode leCode (fun i=>evalTerm (![succ (.var 1),.var 2] i)
      (stepArgs s j (push b x)))=_
    rw [eval_vec2]
    change evalCode leCode ![j+1,b]=_
    rw [le_exact]
    simp [Nat.succ_le_iff]
  rw [hle]
  change (if (if j<b then 1 else 0)=0 then s else s*evalCode nzCode
    (fun _=>evalTerm (queryP p) (stepArgs s j (push b x))))=_
  rw [queryP_exact,nz_exact]
  by_cases hj:j<b <;> simp [hj]

def stageAll {n:Nat} (p:Code (n+1)) (b:Nat) (x:Args n) :=
  stage (.compose one) (stepAll p) (push b x)

theorem stageAll_spec {n:Nat} (p:Code (n+1)) (b:Nat) (x:Args n) (k:Nat):
    stageAll p b x k≤1 ∧
      (stageAll p b x k=1 ↔ ∀ j, j<k→j<b→evalCode p (push j x)≠0) :=by
  induction k with
  | zero=>simp [stageAll,stage,evalCode,evalTerm,one,succ,z]
  | succ k ih=>
    have he:stageAll p b x (k+1)=if k<b then
      if evalCode p (push k x)=0 then 0 else stageAll p b x k else stageAll p b x k :=
      stepAll_exact p _ k b x
    rw [he]
    by_cases hk:k<b
    · rw [if_pos hk]
      by_cases hE:evalCode p (push k x)=0
      · rw [if_pos hE]
        exact ⟨by decide,⟨fun h=>False.elim (by omega),fun hu=>False.elim (hu k (by omega) hk hE)⟩⟩
      · rw [if_neg hE]
        refine ⟨ih.1,?_⟩
        rw [ih.2]
        constructor
        · intro hp j hj hjb
          by_cases h:j=k
          · subst j;exact hE
          · exact hp j (by omega) hjb
        · intro hp j hj hjb
          exact hp j (by omega) hjb
    · rw [if_neg hk]
      refine ⟨ih.1,?_⟩
      rw [ih.2]
      constructor
      · intro hp j hj hjb
        exact hp j (by omega) hjb
      · intro hp j hj hjb
        exact hp j (by omega) hjb

def rawAll {n:Nat} (p:Code (n+1)):Code (n+2):=
  iterCode (.compose one) (stepAll p) (.compose one)

theorem rawAll_exact {n:Nat} (p:Code (n+1)) (c b:Nat) (x:Args n):
    evalCode (rawAll p) (push c (push b x))=stageAll p b x c.size :=by
  apply iter_eval
  intro d
  exact (stageAll_spec p b x d.size).1

/-- Input arguments are clock, bound, and fixed predicate parameters. -/
def fullAll {n:Nat}(p:Code (n+1)):Code (n+2):=
  .compose (chooseT (leT (.var 1) (len (.var 0))) (.app (rawAll p) Term.var) z)

theorem fullAll_eval {n:Nat}(p:Code (n+1))(c b:Nat)(x:Args n):
    evalCode (fullAll p) (push c (push b x))=
      if b≤c.size then stageAll p b x c.size else 0 :=by
  change evalCode chooseCode (fun i=>evalTerm
    (![leT (.var 1) (len (.var 0)),.app (rawAll p) Term.var,z] i)
    (push c (push b x)))=_
  rw [eval_vec3,choose_exact]
  have he:evalTerm (leT (.var 1) (len (.var 0))) (push c (push b x))=
      if b≤c.size then 1 else 0 :=by
    change evalCode leCode (fun i=>evalTerm (![.var 1,len (.var 0)] i) (push c (push b x)))=_
    rw [eval_vec2]
    change evalCode leCode ![b,c.size]=_
    exact le_exact _ _
  have hr:evalTerm (.app (rawAll p) Term.var) (push c (push b x))=
      stageAll p b x c.size:=rawAll_exact p c b x
  rw [he,hr]
  by_cases h:b≤c.size <;> simp [h,evalTerm,evalCode,z]

theorem fullAll_bound {n:Nat}(p:Code (n+1))(c b:Nat)(x:Args n):
    evalCode (fullAll p) (push c (push b x))≤1 :=by
  rw [fullAll_eval]
  split
  · exact (stageAll_spec p b x c.size).1
  · omega

theorem fullAll_exact {n:Nat}(p:Code (n+1))(c b:Nat)(x:Args n):
    evalCode (fullAll p) (push c (push b x))=1 ↔
      b≤c.size ∧ ∀ j,j<b→evalCode p (push j x)≠0 :=by
  rw [fullAll_eval]
  by_cases h:b≤c.size
  · rw [if_pos h,(stageAll_spec p b x c.size).2]
    exact ⟨fun hp=>⟨h,fun j hj=>hp j (by omega) hj⟩,fun hp j _ hj=>hp.2 j hj⟩
  · rw [if_neg h]
    simp [h]

/-- Binder in arbitrary context, de Bruijn index 0 is the bounded variable. -/
def allT {n:Nat}(p:Term (n+1))(c b:Term n):Term n:=
  .app (fullAll (.compose p)) (Fin.cases c (Fin.cases b Term.var))

theorem allT_eval {n:Nat}(p:Term (n+1))(c b:Term n)(x:Args n):
    evalTerm (allT p c b) x=evalCode (fullAll (.compose p))
      (push (evalTerm c x) (push (evalTerm b x) x)):=by
  change evalCode (fullAll (.compose p)) _=_
  congr 1
  funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases <;> rfl

theorem allT_bound {n:Nat}(p:Term (n+1))(c b:Term n)(x:Args n):
    evalTerm (allT p c b) x≤1 :=by
  rw [allT_eval]
  exact fullAll_bound _ _ _ _

theorem allT_exact {n:Nat}(p:Term (n+1))(c b:Term n)(x:Args n):
    evalTerm (allT p c b) x=1 ↔
      evalTerm b x≤(evalTerm c x).size ∧
      ∀ j,j<evalTerm b x→evalTerm p (push j x)≠0 :=by
  rw [allT_eval,fullAll_exact]
  rfl

#print axioms fullAll_exact
#print axioms allT_bound
#print axioms allT_exact
end
end ATG.GeoSISPVForall1097
