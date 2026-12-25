import BinaryPVNamedPower

/-! Generic genuine binary-notation loop with an explicitly formed
clock and bounds. Every transition occurs once per input-clock bit.
This is the reusable bounded-loop component needed by the CN grammar
parser/CYK compiler: no unbounded numeric-time loop is inserted. -/
namespace ATG.BinaryPVIteration
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCut
noncomputable section
set_option maxHeartbeats 1200000

def stepArgs {n:Nat}(z j:Nat)(x:Args n):Args (n+2):=push z (push j x)
def stage {n:Nat}(g:Code n)(h:Code (n+2))(x:Args n):Nat→Nat
  | 0=>evalCode g x
  | j+1=>evalCode h (stepArgs (stage g h x j) j x)

/-- The bound code receives the actual clock and fixed parameters. -/
def stepCode {n:Nat}(h:Code (n+2)):Code (n+2):=
  .compose (.app h (Fin.cases (.var 0) (Fin.cases (len (.var 1)) (fun j=>.var j.succ.succ))))

def iterCode {n:Nat}(g:Code n)(h:Code (n+2))(b:Code (n+1)):Code (n+1):=
  .notation g (stepCode h) (stepCode h) b

theorem step_eval {n:Nat}(h:Code (n+2))(z u:Nat)(x:Args n):
    evalCode (stepCode h) (stepArgs z u x)=evalCode h (stepArgs z u.size x):=by
  change evalCode h _=evalCode h _
  congr 1
  funext j
  cases j using Fin.cases
  · rfl
  · rename_i j
    cases j using Fin.cases <;>rfl

theorem iter_eval {n:Nat}(g:Code n)(h:Code (n+2))(b:Code (n+1))(x:Args n)
    (hb:∀ c:Nat,stage g h x c.size≤evalCode b (push c x))(c:Nat):
    evalCode (iterCode g h b) (push c x)=stage g h x c.size:=by
  induction c using Nat.strong_induction_on with
  | h c ih=>
    by_cases hc:c=0
    · subst c
      change recValue _ _ _ _ (tail (push 0 x)) 0=stage g h x (Nat.size 0)
      rw [Nat.size_zero]
      rw [push_tail,recValue_zero]
      · rfl
      · simpa only [Nat.size_zero,stage] using hb 0
    · have hsize:c.size=(c/2).size+1:=by simpa [msp] using size_half c hc
      have hlt:c/2<c:=by omega
      have hh:=ih (c/2) hlt
      change recValue _ _ _ _ (tail (push c x)) c=stage g h x c.size
      rw [push_tail,recValue,dif_neg hc]
      change evalCode (iterCode g h b) (push (c/2) x)=_ at hh
      have he:recValue (evalCode g) (evalCode (stepCode h)) (evalCode (stepCode h)) (evalCode b) x (c/2)
          =stage g h x (c/2).size:=by
        simpa only [iterCode,evalCode,push_zero,push_tail] using hh
      simp only [he,ite_self]
      change capValue (evalCode (stepCode h) (stepArgs (stage g h x (c/2).size) (c/2) x))
        (evalCode b (push c x))=_
      rw [step_eval,←show stage g h x ((c/2).size+1)=evalCode h (stepArgs (stage g h x (c/2).size) (c/2).size x) by rfl,←hsize]
      exact capValue_eq (hb c)

/-- Actual length-clock algebra: the numeric value may be enormous, but
its *bit length* is exactly the declared sum/product. -/
def clockAdd:Code 2:=.compose (ms (mul (sh (.var 0) one) (sh (.var 1) one)) one)
def clockMul:Code 2:=.compose (ms (sh (.var 0) (.var 1)) one)

theorem size_half_pow (k:Nat):((2^k)/2).size=k:=by
  cases k with
  | zero=>simp [Nat.size_zero]
  | succ k=>
    rw [pow_succ,Nat.mul_div_cancel _ (by decide:0<2),Nat.size_pow]

theorem clockAdd_exact (a b:Nat):(evalCode clockAdd ![a,b]).size=a.size+b.size:=by
  change ((2^(a.size*Nat.size 1)*2^(b.size*Nat.size 1))/2^1).size=_
  rw [Nat.size_one,pow_one]
  rw [Nat.mul_one,Nat.mul_one,←pow_add,size_half_pow]

theorem clockMul_exact (a b:Nat):(evalCode clockMul ![a,b]).size=a.size*b.size:=by
  change ((2^(a.size*b.size))/2).size=_
  exact size_half_pow _

inductive Clock (n:Nat)
  | zero
  | one
  | input (j:Fin n)
  | plus (a b:Clock n)
  | times (a b:Clock n)

def clockTerm {n:Nat}:Clock n→Term n
  | .zero=>z
  | .one=>one
  | .input j=>.var j
  | .plus a b=>.app clockAdd ![clockTerm a,clockTerm b]
  | .times a b=>.app clockMul ![clockTerm a,clockTerm b]

def clockSize {n:Nat}(x:Args n):Clock n→Nat
  | .zero=>0
  | .one=>1
  | .input j=>(x j).size
  | .plus a b=>clockSize x a+clockSize x b
  | .times a b=>clockSize x a*clockSize x b

theorem clock_exact {n:Nat}(p:Clock n)(x:Args n):(evalTerm (clockTerm p) x).size=clockSize x p:=by
  induction p with
  | zero=>exact Nat.size_zero
  | one=>exact Nat.size_one
  | input=>rfl
  | plus a b ha hb=>
    change (evalCode clockAdd ![evalTerm (clockTerm a) x,evalTerm (clockTerm b) x]).size=_
    rw [clockAdd_exact,ha,hb];rfl
  | times a b ha hb=>
    change (evalCode clockMul ![evalTerm (clockTerm a) x,evalTerm (clockTerm b) x]).size=_
    rw [clockMul_exact,ha,hb];rfl

#print axioms step_eval
#print axioms iter_eval
#print axioms size_half_pow
#print axioms clockAdd_exact
#print axioms clockMul_exact
#print axioms clock_exact
end
end ATG.BinaryPVIteration
