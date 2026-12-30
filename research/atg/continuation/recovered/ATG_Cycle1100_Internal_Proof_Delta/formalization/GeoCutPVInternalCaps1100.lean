import GeoCutPVInternalCore1100

/-! Tighten the actual neighbor cap and add a zero-clock cap to the
    represented geometric lift. The changes preserve the original standard
    search on feasible states, but make both size laws consequences of the
    native bounded-recursion axioms in every PV axiom model. -/
namespace ATG.GeoCutPVInternalCaps1100
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVDefiningAxioms ATG.BinaryPVIteration
open ATG.GeoCutPVNeighbor1099 ATG.GeoCutPVMinTheory1099 ATG.GeoCutPVVerify1099
open ATG.GeoCutPVInternalCore1100 ATG.BinaryPVCompare ATG.GeoSISPVSums1097
noncomputable section
set_option maxHeartbeats 3000000

def tightNextLoop : Code 5:=iterCode (.compose (.var 3)) bestStep (.compose (sh (.var 3) one))
def tightNextCode : Code 4:=.compose (.app tightNextLoop ![.var 2,.var 0,.var 1,.var 2,.var 3])

theorem tightNext_exact (q n a s:Nat)(hs:s≤2^a.size):evalCode tightNextCode ![q,n,a,s]=evalCode nextCode ![q,n,a,s]:=by
  change evalCode tightNextLoop (fun j=>evalTerm (![.var 2,.var 0,.var 1,.var 2,.var 3] j) ![q,n,a,s])=_
  rw [eval_vec5]
  change evalCode tightNextLoop (push a ![q,n,a,s])=_
  unfold tightNextLoop
  rw [iter_eval (.compose (.var 3)) bestStep (.compose (sh (.var 3) one)) ![q,n,a,s] (fun c=>?_)]
  · exact (nextCode_exact _ _ _ _).symm
  · change bestStage q n a s c.size≤2^(a.size*Nat.size 1)
    rw [Nat.size_one,Nat.mul_one]
    exact (stage_bound _ _ _ _ _).trans (max_le hs (Nat.le_refl _))

-- Zero-clock cap: no algorithmic change on the standard lift because the
-- literal base already lies below its input-derived cap on every input.
def cappedLiftLoop : Code 5:=.notation liftCode (.compose (.var 0)) (.compose (.var 0)) (.compose (sh (.var 3) one))
def cappedLiftCode : Code 4:=.compose (.app cappedLiftLoop ![z,.var 0,.var 1,.var 2,.var 3])

theorem cappedLift_exact (q n a s:Nat):evalCode cappedLiftCode ![q,n,a,s]=evalCode liftCode ![q,n,a,s]:=by
  change evalCode cappedLiftLoop (fun j=>evalTerm (![z,.var 0,.var 1,.var 2,.var 3] j) ![q,n,a,s])=_
  rw [eval_vec5]
  change evalCode cappedLiftLoop (push 0 ![q,n,a,s])=_
  unfold cappedLiftLoop
  rw [eval_notation_push,recValue_zero]
  change evalCode liftCode ![q,n,a,s]≤2^(a.size*Nat.size 1)
  rw [Nat.size_one,Nat.mul_one]
  exact liftCode_bound _ _ _ _

theorem value_one_const (M:Structure){n m:Nat}(x:Env M n)(y:Env M m):
    value M (one:Term n) x=value M (one:Term m) y:=by
  change M.func .succ _=M.func .succ _
  congr 1; funext i
  change M.func .zero _=M.func .zero _
  congr 1; funext j; exact Fin.elim0 j

theorem bound_reorder (M:Structure){n m:Nat}(x:Env M n)(y:Env M m)(i:Fin n)(j:Fin m)(ha:x i=y j):
    value M (sh (.var i) one) x=value M (sh (.var j) one) y:=by
  unfold sh
  change M.func .smash _=M.func .smash _
  congr 1; funext h; fin_cases h
  · exact ha
  · exact value_one_const M x y

/-- Actual PV model cap law for tight next, with no feasibility premise. -/
theorem tightNext_model (M:Structure)(h:AxModel M)(q n a s:M.Carrier):
    M.le (M.func tightNextCode ![q,n,a,s]) (value M (sh (.var 2) one) ![q,n,a,s]):=by
  unfold tightNextCode
  rw [model_compose M h]
  have ht:value M (.app tightNextLoop ![.var 2,.var 0,.var 1,.var 2,.var 3]) ![q,n,a,s]=M.func tightNextLoop ![a,q,n,a,s]:=by
    change M.func tightNextLoop _=_
    congr 1; funext j; fin_cases j <;> rfl
  rw [ht]
  have hc:=model_notation_bound M h (.compose (.var 3)) (stepCode bestStep) (stepCode bestStep)
    (.compose (sh (.var 3) one)) ![a,q,n,a,s]
  rw [model_compose M h] at hc
  change M.le (M.func tightNextLoop ![a,q,n,a,s]) (value M (sh (.var 3) one) ![a,q,n,a,s]) at hc
  rw [bound_reorder M ![a,q,n,a,s] ![q,n,a,s] 3 2 rfl] at hc
  exact hc

theorem cappedLift_model (M:Structure)(h:AxModel M)(q n a s:M.Carrier):
    M.le (M.func cappedLiftCode ![q,n,a,s]) (value M (sh (.var 2) one) ![q,n,a,s]):=by
  unfold cappedLiftCode
  rw [model_compose M h]
  let zz:=value M z (![q,n,a,s]:Env M 4)
  have ht:value M (.app cappedLiftLoop ![z,.var 0,.var 1,.var 2,.var 3]) ![q,n,a,s]=M.func cappedLiftLoop ![zz,q,n,a,s]:=by
    change M.func cappedLiftLoop _=_
    congr 1; funext j; fin_cases j <;> rfl
  rw [ht]
  have hc:=model_notation_bound M h liftCode (.compose (.var 0)) (.compose (.var 0))
    (.compose (sh (.var 3) one)) ![zz,q,n,a,s]
  rw [model_compose M h] at hc
  change M.le (M.func cappedLiftLoop ![zz,q,n,a,s]) (value M (sh (.var 3) one) ![zz,q,n,a,s]) at hc
  rw [bound_reorder M ![zz,q,n,a,s] ![q,n,a,s] 3 2 rfl] at hc
  exact hc

def Ntight : Code 4:=reorder tightNextCode
def Lcap : Code 4:=reorder cappedLiftCode

theorem model_reorder_eq (M:Structure)(h:AxModel M)(c:Code 4)(x:Env M 3)(s:M.Carrier):
    M.func (reorder c) (extend s x)=M.func c ![x 2,x 1,x 0,s]:=by
  unfold reorder
  rw [model_compose M h]
  change M.func c _=_
  congr 1; funext j; fin_cases j <;> rfl

theorem tight_bound_reordered (M:Structure)(h:AxModel M)(x:Env M 3)(s:M.Carrier):
    M.le (M.func Ntight (extend s x)) (value M candidateBound x):=by
  unfold Ntight
  rw [model_reorder_eq M h]
  have hh:=tightNext_model M h (x 2) (x 1) (x 0) s
  rw [bound_reorder M ![x 2,x 1,x 0,s] x 2 0 rfl] at hh
  exact hh

theorem lift_bound_reordered (M:Structure)(h:AxModel M)(x:Env M 3)(s:M.Carrier):
    M.le (M.func Lcap (extend s x)) (value M candidateBound x):=by
  unfold Lcap
  rw [model_reorder_eq M h]
  have hh:=cappedLift_model M h (x 2) (x 1) (x 0) s
  rw [bound_reorder M ![x 2,x 1,x 0,s] x 2 0 rfl] at hh
  exact hh

#print axioms tightNext_exact
#print axioms cappedLift_exact
#print axioms tight_bound_reordered
#print axioms lift_bound_reordered
end
end ATG.GeoCutPVInternalCaps1100
