import HilbertCore2709
import SubstitutionDepth2677
namespace ATG.PAResearch.L2709
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2669
open ATG.PAResearch.L2677 (underN instMap_depth shiftMap_depth)
set_option maxHeartbeats 2000000

-- Exact free-index side condition for de Bruijn formulas; entering a
-- quantifier increases the forbidden free index by one.
def noVarT (d:Nat):PATerm→Prop
  | .var i=>i≠d
  | .zero=>True
  | .succ t=>noVarT d t
  | .add s t=>noVarT d s∧noVarT d t
  | .mul s t=>noVarT d s∧noVarT d t
def noVarF (d:Nat):DFormula→Prop
  | .eq s t=>noVarT d s∧noVarT d t
  | .imp f g=>noVarF d f∧noVarF d g
  | .neg f=>noVarF d f
  | .all f=>noVarF (d+1) f
  | .ex f=>noVarF (d+1) f

def raiseMap : TS:=fun i=>.var (i+1)
def dropMap : TS:=instMap .zero

theorem drop_raise_term (d:Nat) (t:PATerm) (h:noVarT d t):
    substT (underN raiseMap d) (substT (underN dropMap d) t)=t:=by
  induction t with
  | var i=>
    change i≠d at h
    simp only [substT,dropMap,instMap_depth,if_neg h]
    by_cases hi:i<d
    · rw [if_pos hi]
      change underN (fun j=>.var (j+1)) d i=.var i
      rw [shiftMap_depth,if_pos hi]
    · rw [if_neg hi]
      change underN (fun j=>.var (j+1)) d (i-1)=.var i
      rw [shiftMap_depth,if_neg (by omega),show i-1+1=i by omega]
  | zero=>rfl
  | succ t ih=>exact congrArg PATerm.succ (ih h)
  | add s t ihs iht=>exact congrArg₂ PATerm.add (ihs h.1) (iht h.2)
  | mul s t ihs iht=>exact congrArg₂ PATerm.mul (ihs h.1) (iht h.2)

theorem drop_raise_formula (d:Nat) (f:DFormula) (h:noVarF d f):
    substF (underN raiseMap d) (substF (underN dropMap d) f)=f:=by
  induction f generalizing d with
  | eq s t=>exact congrArg₂ DFormula.eq (drop_raise_term d s h.1) (drop_raise_term d t h.2)
  | imp f g ihf ihg=>exact congrArg₂ DFormula.imp (ihf d h.1) (ihg d h.2)
  | neg f ih=>exact congrArg DFormula.neg (ih d h)
  | all f ih=>exact congrArg DFormula.all (ih (d+1) h)
  | ex f ih=>exact congrArg DFormula.ex (ih (d+1) h)

theorem exact_sidecondition (f:DFormula) (h:noVarF 0 f):
    liftFormula (instAny f .zero)=f:=drop_raise_formula 0 f h

-- A usual quantifier shift axiom with a syntactic no-free-variable side
-- condition is exactly the de Bruijn all_shift axiom, after dropping the
-- unused variable in its antecedent outside the quantifier.
theorem standard_shift_side (f g:DFormula) (h:noVarF 0 f):
    Nonempty (HilbertPA (.imp (.all (.imp f g)) (.imp (instAny f .zero) (.all g)))):=by
  have p:=HilbertPA.all_shift (instAny f .zero) g
  rw [exact_sidecondition f h] at p
  exact ⟨p⟩

#print axioms drop_raise_term
#print axioms drop_raise_formula
#print axioms exact_sidecondition
#print axioms standard_shift_side
end ATG.PAResearch.L2709
