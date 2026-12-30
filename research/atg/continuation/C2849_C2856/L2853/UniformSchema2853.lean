import NativeInstances2821
import UnderPR2685
import DiagonalActual2805
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2709 ATG.PAResearch.L2669 ATG.PAResearch.L2685
open ATG.PAResearch.L2717 ATG.PAResearch.L2773
open Primrec
open Arithmetic (feval push)
set_option maxHeartbeats 1500000

-- Replace the two outer numeric arguments in the literal matrix by
-- ordinary unary numerals, using actual capture-avoiding instAny.
def schemaInstance2853 (f:DFormula)(e d:Nat):DFormula:=
  instAny (instAny (.ex (.ex f)) (PATerm.numeral d)) (PATerm.numeral e)

noncomputable def exBoundedSubst2853 {f:DFormula}(h:ExBounded2813 f)(s:TS):ExBounded2813 (substF s f):=by
  induction h generalizing s with
  | base b=>exact .base (.subst _ b)
  | ex b ih=>exact .ex (ih (under s))

noncomputable def schemaBound2853 {f:DFormula}(hf:Bounded f)(e d:Nat):
    ExBounded2813 (schemaInstance2853 f e d):=
  exBoundedSubst2853 (exBoundedSubst2853 (.ex (.ex (.base hf))) (instMap (PATerm.numeral d))) (instMap (PATerm.numeral e))

theorem instBound2853 {f:DFormula}{n:Nat}(hf:FBound2805 (n+1) f){t:PATerm}(ht:TBound2805 n t):
    FBound2805 n (instAny f t):=by
  apply substF_bound2805 (a:=n+1) _ hf
  intro i hi
  cases i with
  | zero=>exact ht
  | succ i=>exact Nat.lt_of_succ_lt_succ hi

theorem schemaClosed2853 {f:DFormula}(hf:FBound2805 4 f)(e d:Nat):
    FBound2805 0 (schemaInstance2853 f e d):=
  instBound2853 (instBound2853 (show FBound2805 2 (.ex (.ex f)) from hf) (numeral_bound2805 _ d))
    (numeral_bound2805 _ e)

theorem schemaTruth2853 (f:DFormula)(e d:Nat)(ρ:Nat→Nat):
    feval StandardNat ρ (schemaInstance2853 f e d)↔feval StandardNat (push d (push e ρ)) (.ex (.ex f)):=by
  rw [schemaInstance2853,instAny_eval,numeralM_eval,std_numM,instAny_eval,numeralM_eval,std_numM]

theorem schemaProof2853 {f:DFormula}(hf:Bounded f)(hc:FBound2805 4 f)
    (h:feval StandardNat (fun _=>(0:Nat)) (.all (.all (.ex (.ex f))))) (e d:Nat):
    Nonempty (HilbertPA (schemaInstance2853 f e d)):=by
  change ∀e d:Nat,feval StandardNat (push d (push e (fun _=>(0:Nat)))) (.ex (.ex f)) at h
  exact exBounded_standard_complete2813 (schemaBound2853 hf e d) (schemaClosed2853 hc e d)
    (fun _=>0) ((schemaTruth2853 f e d _).mpr (h e d))

theorem schemaInstancePR2853(f:DFormula):Primrec₂ (schemaInstance2853 f):=by
  have h1:Primrec (fun d:Nat=>instAny (.ex (.ex f)) (PATerm.numeral d)):=
    instAny_PR.comp (const _) numeral_PR2805
  exact (instAny_PR.comp (h1.comp snd) (numeral_PR2805.comp fst)).to₂

theorem schemaCodePR2853 (f:DFormula):Primrec₂ (fun e d=>gnumDF (schemaInstance2853 f e d)):=
  (form_encode_PR.comp (schemaInstancePR2853 f)).to₂

#print axioms instBound2853
#print axioms schemaClosed2853
#print axioms schemaTruth2853
#print axioms schemaProof2853
#print axioms schemaInstancePR2853
#print axioms schemaCodePR2853
end ATG.PAResearch.L2781
