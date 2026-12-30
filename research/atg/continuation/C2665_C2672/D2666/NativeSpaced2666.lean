import SpacedDigits2666
import BinaryPVIteration
namespace D2666
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration
noncomputable section

-- Parameters: the actual recursion clock g and input length marker n.
-- The recurrence ignores the clock bit and performs one radix append.
def spSeed : Code 1 := .compose z
def spStep : Code 3 := .compose (succ (mul (sh (.var 2) one) (.var 0)))
def spBound : Code 2 := .compose (sh (.var 1) (.var 0))
def spacedCode : Code 2 := iterCode spSeed spStep spBound

theorem spStep_exact (n a j:Nat) :
    evalCode spStep (stepArgs a j (fun _=>n))=1+2^n.size*a:=by
  change 2^(n.size*Nat.size 1)*a+1=_
  rw [Nat.size_one,Nat.mul_one,Nat.add_comm]

theorem stage_exact (n j:Nat) :
    stage spSeed spStep (fun _=>n) j=space (2^n.size) j := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [stage,spStep_exact,ih,space]

theorem spacedCode_exact (g n:Nat) (hn:0<n) :
    evalCode spacedCode (push g (fun _=>n))=space (2^n.size) g.size := by
  rw [spacedCode,iter_eval,stage_exact]
  intro c
  rw [stage_exact]
  change space (2^n.size) c.size ≤ 2^(n.size*c.size)
  rw [pow_mul]
  exact (space_bound _ _ (by
    have hn0:0<n.size:=by
      by_cases h:n.size=0
      · have e:n<2^0 := Nat.size_le.mp (by omega)
        omega
      · omega
    simpa using (Nat.pow_lt_pow_right (by decide:1<2) hn0))).le

-- Actual three-marker KPT source: t,n,g. The proposal ignores t
-- but its paid cap follows from |t|=|n|*|g| in the intended scaling.
def proposal : Code 3:=.compose (.app spacedCode ![.var 2,.var 1])

theorem proposal_exact (t n g:Nat) (hn:0<n) :
    evalCode proposal ![t,n,g]=space (2^n.size) g.size := by
  change evalCode spacedCode (fun j=>evalTerm ((![.var 2,.var 1]:Fin 2→Term 3) j) ![t,n,g])=_
  have h : (fun j=>evalTerm ((![.var 2,.var 1]:Fin 2→Term 3) j) ![t,n,g])=push g (fun _=>n):=by
    funext j
    cases j using Fin.cases
    · rfl
    · rename_i j
      cases j using Fin.cases
      · rfl
      · rename_i k
        exact Fin.elim0 k
  rw [h,spacedCode_exact g n hn]

theorem proposal_paid (t n g:Nat) (hn:0<n) (ht:t.size=n.size*g.size) :
    evalCode proposal ![t,n,g]<2^t.size := by
  rw [proposal_exact _ _ _ hn,ht,pow_mul]
  apply space_bound
  have hn0:0<n.size:=by
    by_cases h:n.size=0
    · have e:n<2^0 := Nat.size_le.mp (by omega)
      omega
    · omega
  simpa using (Nat.pow_lt_pow_right (by decide:1<2) hn0)

theorem actual_isolated (t n g D i:Nat) (hn:0<n)
    (hD:D<2^(n.size-1)) (hodd:D%2=1) (hi:i<g.size) :
    let d:=(D*evalCode proposal ![t,n,g] / (2^n.size)^i) % 2^n.size
    d%2=1 ∧ d<2^(n.size-1) := by
  rw [proposal_exact _ _ _ hn]
  have hn0:0<n.size:=by
    by_cases h:n.size=0
    · have e:n<2^0 := Nat.size_le.mp (by omega)
      omega
    · omega
  exact isolated_digits n.size D g.size i hn0 hD hodd hi

-- A broader long-output notation source: repeat an arbitrary
-- paid N-bit word v, not only a single bit per block.
def repSeed : Code 2:=.compose z
def repStep : Code 4:=.compose (add (mul (sh (.var 2) one) (.var 0)) (.var 3))
def repBound : Code 3:=.compose (sh (.var 1) (.var 0))
def repeatCode : Code 3:=iterCode repSeed repStep repBound

theorem repStep_exact (n v a j:Nat) :
    evalCode repStep (stepArgs a j ![n,v])=v+2^n.size*a:=by
  change 2^(n.size*Nat.size 1)*a+v=_
  rw [Nat.size_one,Nat.mul_one,Nat.add_comm]

theorem repeat_stage (n v j:Nat) :
    stage repSeed repStep ![n,v] j=v*space (2^n.size) j:=by
  induction j with
  | zero=>simp [stage,repSeed,z,space,evalCode,evalTerm]
  | succ j ih=>rw [stage,repStep_exact,ih,scale_space_cons]

theorem repeatCode_exact (g n v:Nat) (hv:v<2^n.size) :
    evalCode repeatCode (push g ![n,v])=v*space (2^n.size) g.size:=by
  rw [repeatCode,iter_eval,repeat_stage]
  intro c
  rw [repeat_stage]
  change v*space (2^n.size) c.size≤2^(n.size*c.size)
  rw [pow_mul]
  exact (scale_space_bound _ _ _ (Nat.two_pow_pos _) hv).le

theorem repeatCode_address (g n v j:Nat) (hn:0<n.size)
    (hv:v<2^n.size) (hj:j<n.size*g.size) :
    (evalCode repeatCode (push g ![n,v])).testBit j=v.testBit (j%n.size):=by
  rw [repeatCode_exact _ _ _ hv]
  exact repeat_address _ _ _ _ hn hj hv

#print axioms repStep_exact
#print axioms repeat_stage
#print axioms repeatCode_exact
#print axioms repeatCode_address
#print axioms spStep_exact
#print axioms stage_exact
#print axioms spacedCode_exact
#print axioms proposal_exact
#print axioms proposal_paid
#print axioms actual_isolated
end
end D2666
