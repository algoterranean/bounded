import BinaryPVHalvingWitness1071

/-! Actual formed successor-edge witness by length-time bisection.
The test need not be monotone; only endpoint truth/falsity are
maintained. No enumeration or minimization over the numeric interval. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
namespace ATG.BinaryPVBisectionWitness1071
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut
noncomputable section

def delta {n:Nat}:Term (n+3):=ms (sh (.var 2) one) (succ (.var 1))
def mid {n:Nat}:Term (n+3):=add (.var 0) delta
def capped {n:Nat}:Term (n+3):=chooseT (leT mid (.var 2)) mid (.var 2)
def query {n:Nat}(p:Code (n+1)):Term (n+3):=
  .app p (Fin.cases capped (fun j=>.var j.succ.succ.succ))
def step {n:Nat}(p:Code (n+1)):Code (n+3):=
  .compose (chooseT (query p) mid (.var 0))
def boundCode {n:Nat}:Code (n+2):=.compose (sh (.var 1) one)
def stageAt {n:Nat}(p:Code (n+1))(y:Nat)(x:Args n)(j:Nat):Nat:=
  stage (.compose z) (step p) (push y x) j
def witness {n:Nat}(p:Code (n+1)):Code (n+1):=
  .compose (.app (iterCode (.compose z) (step p) boundCode)
    (Fin.cases (.var 0) Term.var))

theorem midpoint_exact {n:Nat}(z j y:Nat)(x:Args n):
    evalTerm (mid (n:=n)) (stepArgs z j (push y x))=z+msp (2^y.size) (j+1):=by
  change z+msp (2^(y.size*Nat.size 1)) (j+1)=_
  rw [Nat.size_one,Nat.mul_one]
theorem capped_exact {n:Nat}(z j y:Nat)(x:Args n):
    evalTerm (capped (n:=n)) (stepArgs z j (push y x))=min (z+msp (2^y.size) (j+1)) y:=by
  change evalCode chooseCode (fun i=>evalTerm (![leT mid (.var 2),mid,.var 2] i) (stepArgs z j (push y x)))=_
  rw [eval_vec3,choose_exact]
  change (if evalCode leCode (fun i=>evalTerm (![mid,.var 2] i) (stepArgs z j (push y x)))=0
      then y else evalTerm mid (stepArgs z j (push y x)))=_
  rw [eval_vec2,le_exact,midpoint_exact]
  change (if (if z+msp (2^y.size) (j+1)≤y then 1 else 0)=0 then y else z+msp (2^y.size) (j+1))=min (z+msp (2^y.size) (j+1)) y
  by_cases h:z+msp (2^y.size) (j+1)≤y <;> simp [h,min_def]
theorem query_exact {n:Nat}(p:Code (n+1))(z j y:Nat)(x:Args n):
    evalTerm (query p) (stepArgs z j (push y x))=
      evalCode p (push (min (z+msp (2^y.size) (j+1)) y) x):=by
  change evalCode p _=_
  congr 1
  funext i
  cases i using Fin.cases
  · exact capped_exact _ _ _ _
  · rfl

theorem step_exact {n:Nat}(p:Code (n+1))(z j y:Nat)(x:Args n):
    evalCode (step p) (stepArgs z j (push y x))=
      if evalCode p (push (min (z+msp (2^y.size) (j+1)) y) x)=0
        then z else z+msp (2^y.size) (j+1):=by
  change evalCode chooseCode (fun i=>evalTerm (![query p,mid,.var 0] i) (stepArgs z j (push y x)))=_
  rw [eval_vec3,choose_exact,query_exact,midpoint_exact]
  rfl

theorem step_msp (a j:Nat):2*msp a (j+1)≤msp a j:=by
  rcases msp_parity a j with h|h <;> omega

theorem stage_bound {n:Nat}(p:Code (n+1))(y:Nat)(x:Args n)(j:Nat):
    stageAt p y x j + msp (2^y.size) j≤2^y.size:=by
  induction j with
  | zero=>simp [stageAt,stage,evalCode,evalTerm,z,msp]
  | succ j ih=>
    have hh:stageAt p y x (j+1)=
      if evalCode p (push (min (stageAt p y x j+msp (2^y.size) (j+1)) y) x)=0
      then stageAt p y x j else stageAt p y x j+msp (2^y.size) (j+1):=step_exact _ _ _ _ _
    rw [hh]
    have hd:=step_msp (2^y.size) j
    split <;> omega

theorem witness_exact {n:Nat}(p:Code (n+1))(y:Nat)(x:Args n):
    evalCode (witness p) (push y x)=stageAt p y x y.size:=by
  change evalCode (iterCode (.compose z) (step p) boundCode)
    (fun j=>evalTerm (Fin.cases (.var 0) Term.var j) (push y x))=_
  have he:(fun j=>evalTerm (Fin.cases (.var 0) Term.var j) (push y x))=
      push y (push y x):=by funext j;cases j using Fin.cases <;> rfl
  rw [he]
  apply iter_eval
  intro c
  change stageAt p y x c.size≤2^(y.size*Nat.size 1)
  rw [Nat.size_one,Nat.mul_one]
  have h:=stage_bound p y x c.size
  omega

theorem msp_pow (L j:Nat)(h:j≤L):msp (2^L) j=2^(L-j):=by
  unfold msp
  rw [show 2^L=2^(L-j)*2^j by rw [←pow_add];congr 1;omega,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem stage_bracket {n:Nat}(p:Code (n+1))(y:Nat)(x:Args n)
    (h0:evalCode p (push 0 x)≠0)(hy:evalCode p (push y x)=0)
    (j:Nat)(hj:j≤y.size):
    evalCode p (push (min (stageAt p y x j) y) x)≠0 ∧
      evalCode p (push (min (stageAt p y x j+msp (2^y.size) j) y) x)=0:=by
  induction j with
  | zero=>
    change evalCode p (push (min 0 y) x)≠0 ∧
      evalCode p (push (min (0+msp (2^y.size) 0) y) x)=0
    simp only [Nat.zero_min,Nat.zero_add,msp_pow _ 0 (Nat.zero_le _),Nat.sub_zero]
    rw [Nat.min_eq_right (Nat.lt_size_self y).le]
    exact ⟨h0,hy⟩
  | succ j ih=>
    have ih:=ih (by omega)
    have hD:2*msp (2^y.size) (j+1)=msp (2^y.size) j:=by
      rw [msp_pow _ _ hj,msp_pow _ _ (Nat.le_of_lt hj)]
      rw [←pow_succ']
      congr 1
      omega
    have hstep:stageAt p y x (j+1)=
      if evalCode p (push (min (stageAt p y x j+msp (2^y.size) (j+1)) y) x)=0
      then stageAt p y x j else stageAt p y x j+msp (2^y.size) (j+1):=step_exact _ _ _ _ _
    rw [hstep]
    split
    · rename_i h
      exact ⟨ih.1,h⟩
    · rename_i h
      refine ⟨h,?_⟩
      convert ih.2 using 3 <;> omega

/-- The ordinary successor counterexample is found in |y| many actual
steps even if A alternates arbitrarily often. -/
theorem witness_spec {n:Nat}(p:Code (n+1))(y:Nat)(x:Args n)
    (h0:evalCode p (push 0 x)≠0)(hy:evalCode p (push y x)=0):
    let w:=evalCode (witness p) (push y x)
    w+1≤y ∧ evalCode p (push w x)≠0 ∧ evalCode p (push (w+1) x)=0:=by
  rw [witness_exact]
  dsimp only
  have h:=stage_bracket p y x h0 hy y.size le_rfl
  rw [msp_pow _ _ le_rfl,Nat.sub_self,pow_zero] at h
  have hlo:stageAt p y x y.size<y:=by
    by_contra! hn
    rw [Nat.min_eq_right hn,hy] at h
    exact h.1 rfl
  rw [Nat.min_eq_left hlo.le,Nat.min_eq_left (by omega)] at h
  exact ⟨by omega,h.1,h.2⟩

#print axioms step_exact
#print axioms stage_bound
#print axioms witness_exact
#print axioms stage_bracket
#print axioms witness_spec
end
end ATG.BinaryPVBisectionWitness1071
