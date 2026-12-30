import FreeSide2709
namespace ATG.PAResearch.L2709
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2669
open ATG.PAResearch.L2677 (underN instMap_depth shiftMap_depth)
set_option maxHeartbeats 2000000

theorem raise_avoids_term (d:Nat) (t:PATerm):
    noVarT d (substT (underN raiseMap d) t):=by
  induction t with
  | var i=>
    change noVarT d (underN (fun j=>.var (j+1)) d i)
    rw [shiftMap_depth]
    split <;> simp [noVarT] <;> omega
  | zero=>trivial
  | succ t ih=>exact ih
  | add s t ihs iht=>exact ⟨ihs,iht⟩
  | mul s t ihs iht=>exact ⟨ihs,iht⟩

theorem raise_avoids_formula (d:Nat) (f:DFormula):
    noVarF d (substF (underN raiseMap d) f):=by
  induction f generalizing d with
  | eq s t=>exact ⟨raise_avoids_term d s,raise_avoids_term d t⟩
  | imp f g ihf ihg=>exact ⟨ihf d,ihg d⟩
  | neg f ih=>exact ih d
  | all f ih=>exact ih (d+1)
  | ex f ih=>exact ih (d+1)

theorem raise_drop_term (d:Nat) (t:PATerm):
    substT (underN dropMap d) (substT (underN raiseMap d) t)=t:=by
  induction t with
  | var i=>
    change substT (underN dropMap d) (underN (fun j=>.var (j+1)) d i)=.var i
    rw [shiftMap_depth]
    split
    · rename_i h
      change underN (instMap .zero) d i=.var i
      rw [instMap_depth,if_pos h]
    · rename_i h
      change underN (instMap .zero) d (i+1)=.var i
      rw [instMap_depth,if_neg (by omega),if_neg (by omega)]
      congr 1
  | zero=>rfl
  | succ t ih=>exact congrArg PATerm.succ ih
  | add s t ihs iht=>exact congrArg₂ PATerm.add ihs iht
  | mul s t ihs iht=>exact congrArg₂ PATerm.mul ihs iht

theorem raise_drop_formula (d:Nat) (f:DFormula):
    substF (underN dropMap d) (substF (underN raiseMap d) f)=f:=by
  induction f generalizing d with
  | eq s t=>exact congrArg₂ DFormula.eq (raise_drop_term d s) (raise_drop_term d t)
  | imp f g ihf ihg=>exact congrArg₂ DFormula.imp (ihf d) (ihg d)
  | neg f ih=>exact congrArg DFormula.neg (ih d)
  | all f ih=>exact congrArg DFormula.all (ih (d+1))
  | ex f ih=>exact congrArg DFormula.ex (ih (d+1))

theorem lift_sidecondition_iff (f:DFormula):noVarF 0 f↔∃g,liftFormula g=f:=by
  constructor
  · intro h;exact ⟨instAny f .zero,exact_sidecondition f h⟩
  · rintro ⟨g,rfl⟩;exact raise_avoids_formula 0 g

theorem drop_lift_inverse (f:DFormula):instAny (liftFormula f) .zero=f:=raise_drop_formula 0 f

#print axioms lift_sidecondition_iff
#print axioms drop_lift_inverse
end ATG.PAResearch.L2709
