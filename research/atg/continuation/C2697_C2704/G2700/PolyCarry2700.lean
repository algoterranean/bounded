import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ATG.G2700

def delta (R:Int→Int) (j:Int):Int := R (j+1)-R j

def iterDelta : Nat→(Int→Int)→Int→Int
  | 0,R=>R
  | q+1,R=>iterDelta q (delta R)

/-- Numerator of fixed-degree polynomial particular solution of
B q(j+1)-q(j)=R(j), denominator (B-1)^(degree+1). -/
def numerator (B:Int) : Nat→(Int→Int)→Int→Int
  | 0,R=>R
  | q+1,R=>fun j=>(B-1)^(q+1)*R j-B*numerator B q (delta R) j

theorem particular_exact (B:Int) (q:Nat) (R:Int→Int)
    (h:∀ j,iterDelta (q+1) R j=0) (j:Int) :
    B*numerator B q R (j+1)-numerator B q R j=(B-1)^(q+1)*R j := by
  induction q generalizing R j with
  | zero =>
    have he : R (j+1)-R j=0:=h j
    simp only [numerator,pow_one]
    have hh:R (j+1)=R j:=by omega
    rw [hh]
    ring
  | succ q ih =>
    have h' : ∀ x,iterDelta (q+1) (delta R) x=0 := h
    have he:=ih (delta R) h' j
    simp only [numerator]
    calc
      B*((B-1)^(q+1)*R (j+1)-B*numerator B q (delta R) (j+1))-
          ((B-1)^(q+1)*R j-B*numerator B q (delta R) j)
        =(B-1)^(q+1)*(B*R (j+1)-R j) -
          B*(B*numerator B q (delta R) (j+1)-numerator B q (delta R) j):=by ring
      _=(B-1)^(q+1)*(B*R (j+1)-R j)-B*((B-1)^(q+1)*delta R j):=by rw [he]
      _=(B-1)^(q+2)*R j:=by
        unfold delta
        rw [show q+2=(q+1)+1 by omega,pow_succ]
        ring

def acc (B:Int) (R:Int→Int) (c:Int):Nat→Int
  | 0=>c
  | n+1=>acc B R c n+R (n:Int)*B^n

def carry (B:Int) (R:Int→Int) (c:Int):Nat→Int
  | 0=>c
  | n+1=>(carry B R c n+R n)/B

def correction (B:Int) (q:Nat) (R:Int→Int) (c:Int):Int :=
  (B-1)^(q+1)*c-numerator B q R 0

theorem closed_acc (B:Int) (q:Nat) (R:Int→Int) (c:Int)
    (h:∀ j,iterDelta (q+1) R j=0) (n:Nat) :
    (B-1)^(q+1)*acc B R c n=
      numerator B q R n*B^n+correction B q R c := by
  induction n with
  | zero => simp [acc,correction]
  | succ n ih =>
    simp only [acc]
    rw [mul_add,ih,pow_succ B n]
    have he:=particular_exact B q R h n
    push_cast
    have hh: (B-1)^(q+1)*R n=B*numerator B q R ((n:Int)+1)-numerator B q R n := he.symm
    rw [←mul_assoc,hh]
    ring

theorem carry_acc (B:Int) (R:Int→Int) (c:Int) (hB:0<B) (n:Nat) :
    carry B R c n=acc B R c n/B^n := by
  induction n with
  | zero=>simp [carry,acc]
  | succ n ih =>
    simp only [carry,acc,pow_succ]
    rw [ih,←Int.ediv_ediv_of_nonneg (pow_nonneg hB.le _)]
    rw [mul_comm (R (n:Int)) (B^n),Int.add_mul_ediv_left _ _ (pow_ne_zero _ hB.ne')]

/-- Concrete degree-two raw digit sequences, including piecewise
quadratic repeated triple products. -/
theorem quad_differences (a b c:Int) (j:Int) :
    iterDelta 3 (fun z=>a*z*z+b*z+c) j=0 := by
  simp [iterDelta,delta]
  ring

#print axioms particular_exact
#print axioms closed_acc
#print axioms carry_acc
#print axioms quad_differences
end ATG.G2700
