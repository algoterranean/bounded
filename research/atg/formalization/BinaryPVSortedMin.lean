import BinaryPVSortedComprehension
import BinaryPVCompare

/-! Actual bounded minimization on a unary number represented by the
length of a binary clock. A nonzero packed state is one marker at the
first matching index; zero means no earlier match. -/
namespace ATG.BinaryPVSortedMin
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration ATG.BinaryPVCut
open ATG.BinaryPVRawIteration ATG.BinaryPVSortedRep ATG.BinaryPVSortedComprehension
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.GrammarVPVSorted ATG.GrammarVPVSchemes
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 1200000

def minStep {n:Nat}(p:Code (n+1)):Code (n+2):=
  .compose (chooseT (.var 0) (.var 0)
    (chooseT (.app p (fun j=>.var j.succ)) (sh (.var 1) one) z))
def minRaw {n:Nat}(p:Code (n+1)):Code (n+1):=
  .notation (.compose z) (minStep p) (minStep p) (.compose (sh (.var 0) one))

def minState (P:Nat→Prop)(j:Nat):Nat:=if least j P<j then 2^(least j P) else 0

theorem least_next (P:Nat→Prop)(j:Nat):
    least (j+1) P=if least j P<j then least j P else if P j then j else j+1:=by
  have h0:=least_spec j P 0
  have hL:=least_le (j+1) P
  by_cases h:least j P<j
  · rw [if_pos h]
    have hm:least (j+1) P≤least j P:=by
      by_contra hn
      exact (least_spec (j+1) P (least j P)).2.2 (by omega) (h0.2.1 h)
    by_contra hn
    have he:least (j+1) P<least j P:=by omega
    exact (least_spec j P (least (j+1) P)).2.2 he ((least_spec (j+1) P 0).2.1 (by omega))
  · rw [if_neg h]
    have hj:least j P=j:=by omega
    have hm:j≤least (j+1) P:=by
      by_contra hn
      have he:least (j+1) P<least j P:=by omega
      exact (least_spec j P (least (j+1) P)).2.2 he ((least_spec (j+1) P 0).2.1 (by omega))
    by_cases hp:P j
    · rw [if_pos hp]
      by_contra hn
      exact (least_spec (j+1) P j).2.2 (by omega) hp
    · rw [if_neg hp]
      by_contra hn
      have he:least (j+1) P=j:=by omega
      apply hp
      exact he ▸ (least_spec (j+1) P 0).2.1 (by omega)

theorem minState_step (P:Nat→Prop)(j:Nat):
    minState P (j+1)=if minState P j=0 then (if P j then 2^j else 0) else minState P j:=by
  unfold minState
  rw [least_next]
  by_cases h:least j P<j
  · rw [if_pos h,if_pos h]
    have hn:2^(least j P)≠0:=Nat.ne_of_gt (Nat.two_pow_pos _)
    simp [h,hn,show least j P<j+1 by omega]
  · rw [if_neg h,if_neg h]
    by_cases hp:P j <;> simp [hp]

theorem minState_bound (P:Nat→Prop)(j:Nat):minState P j≤2^j:=by
  unfold minState
  split
  · exact Nat.pow_le_pow_right (by decide) (least_le j P)
  · exact Nat.zero_le _

theorem minStep_eval {n:Nat}(p:Code (n+1))(s u:Nat)(x:Args n):
    evalCode (minStep p) (stepArgs s u x)=if s=0 then
      (if evalCode p (push u x)=0 then 0 else 2^u.size) else s:=by
  change evalCode chooseCode (fun j=>evalTerm (![.var 0,.var 0,
    chooseT (.app p (fun j=>.var j.succ)) (sh (.var 1) one) z] j) (stepArgs s u x))=_
  rw [eval_vec3,choose_exact]
  change (if s=0 then evalCode chooseCode (fun j=>evalTerm
    (![.app p (fun j=>.var j.succ),sh (.var 1) one,z] j) (stepArgs s u x)) else s)=_
  rw [eval_vec3,choose_exact]
  change (if s=0 then if evalCode p (push u x)=0 then 0 else 2^(u.size*Nat.size 1) else s)=_
  rw [Nat.size_one,Nat.mul_one]

theorem minRaw_exact {n:Nat}{arg:Fin n→Ty}(p:Code (n+1))(P:Nat→Env arg→Prop)(hp:PredicateRep p P)
    (x:Args n)(c:Nat):
    evalCode (minRaw p) (push c x)=minState (fun j=>P j (decodeEnv arg x)) c.size:=by
  apply raw_iter_exact
  · simp [minState];rfl
  · intro u
    rw [minStep_eval,hp,minState_step]
    by_cases h:P u.size (decodeEnv arg x) <;> simp [h]
  · intro d
    change minState (fun j=>P j (decodeEnv arg x)) d.size≤2^(d.size*Nat.size 1)
    rw [Nat.size_one,Nat.mul_one]
    exact minState_bound _ _

def minFinish:Code 2:=.compose (chooseT (.var 0) (ms (.var 0) one) (.var 1))
def minCode {n:Nat}{arg:Fin n→Ty}(p:Code (n+1))(t:Base arg):Code n:=
  .compose (.app minFinish ![
    .app (minRaw p) (Fin.cases (.app (baseCode t) Term.var) Term.var),.app (baseCode t) Term.var])

theorem minFinish_exact (s c:Nat):(evalCode minFinish ![s,c]).size=
    if s=0 then c.size else (s/2).size:=by
  change (evalCode chooseCode (fun j=>evalTerm (![.var 0,ms (.var 0) one,.var 1] j) ![s,c])).size=_
  rw [eval_vec3,choose_exact]
  change (if s=0 then c else s/2).size=_
  split <;>rfl

theorem min_rep {n:Nat}{arg:Fin n→Ty}(p:Code (n+1))(P:Nat→Env arg→Prop)(hp:PredicateRep p P)(t:Base arg):
    Rep (minCode p t) (boundedMin P t.op):=by
  intro x
  let c:=evalCode (baseCode t) x
  change (evalCode minFinish (fun j=>evalTerm
    (![.app (minRaw p) (Fin.cases (.app (baseCode t) Term.var) Term.var),.app (baseCode t) Term.var] j) x)).size=_
  rw [eval_vec2]
  change (evalCode minFinish ![evalCode (minRaw p) (push c x),c]).size=_
  rw [minFinish_exact,minRaw_exact p P hp]
  have hc:c.size=t.op.run (decodeEnv arg x):=base_rep t x
  change _=least (t.op.run (decodeEnv arg x)) _
  rw [←hc]
  unfold minState
  by_cases h:least c.size (fun j=>P j (decodeEnv arg x))<c.size
  · rw [if_pos h,if_neg (Nat.ne_of_gt (Nat.two_pow_pos _)),size_half_pow]
  · rw [if_neg h,if_pos rfl]
    have hh:=least_le c.size (fun j=>P j (decodeEnv arg x))
    omega

#print axioms least_next
#print axioms minState_step
#print axioms minState_bound
#print axioms minStep_eval
#print axioms minRaw_exact
#print axioms minFinish_exact
#print axioms min_rep
end
end ATG.BinaryPVSortedMin
