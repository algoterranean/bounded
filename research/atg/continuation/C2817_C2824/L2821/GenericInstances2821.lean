import SigmaCompleteness2813
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2709 ATG.PAResearch.L2717 ATG.PAResearch.L2773
open Arithmetic (feval push teval)
set_option maxHeartbeats 2000000

-- Fix two outer universal numerical parameters, preserving the two
-- existential variables. Higher indices normalized to zero by args2.
def numPairMap2821 (e d:Nat):TS:=args2 (PATerm.numeral d) (PATerm.numeral e)
def instanceMatrixMap2821 (e d:Nat):TS:=under (under (numPairMap2821 e d))
def twoInstance2821 (f:DFormula)(e d:Nat):DFormula:=
  .ex (.ex (substF (instanceMatrixMap2821 e d) f))

noncomputable def twoInstanceBound2821 {f:DFormula}(hf:Bounded f)(e d:Nat):
    ExBounded2813 (twoInstance2821 f e d):=
  .ex (.ex (.base (.subst _ hf)))

theorem twoInstance_eq_subst2821 (f:DFormula)(e d:Nat):
    twoInstance2821 f e d=substF (numPairMap2821 e d) (.ex (.ex f)):=rfl

theorem twoInstanceClosed2821 (f:DFormula)(e d:Nat):FBound2805 0 (twoInstance2821 f e d):=by
  rw [twoInstance_eq_subst2821]
  apply substF_allbound2805 (b:=0)
  intro i
  rcases i with _|_|i
  · exact numeral_bound2805 _ _
  · exact numeral_bound2805 _ _
  · trivial

theorem pairEnv_standard2821 (e d:Nat)(ρ:Nat→Nat):
    Arithmetic.envT StandardNat ρ (numPairMap2821 e d)=
      push d (push e (fun _=>(0:Nat))):=by
  funext i
  rcases i with _|_|i
  · change teval StandardNat ρ (PATerm.numeral d)=d
    rw [numeralM_eval,std_numM]
  · change teval StandardNat ρ (PATerm.numeral e)=e
    rw [numeralM_eval,std_numM]
  · rfl

theorem twoInstanceStandard2821 (f:DFormula)(e d:Nat)(ρ:Nat→Nat):
    feval StandardNat ρ (twoInstance2821 f e d)↔
      feval StandardNat (push d (push e (fun _=>(0:Nat)))) (.ex (.ex f)):=by
  rw [twoInstance_eq_subst2821,Arithmetic.substF_eval,pairEnv_standard2821]

theorem twoInstanceProof2821 {f:DFormula}(hf:Bounded f)
    (h:feval StandardNat (fun _=>(0:Nat)) (.all (.all (.ex (.ex f))))) (e d:Nat):
    Nonempty (HilbertPA (twoInstance2821 f e d)):=by
  change ∀e d:Nat,feval StandardNat (push d (push e (fun _=>(0:Nat)))) (.ex (.ex f)) at h
  exact exBounded_standard_complete2813 (twoInstanceBound2821 hf e d)
    (twoInstanceClosed2821 f e d) (fun _=>(0:Nat))
    ((twoInstanceStandard2821 f e d (fun _=>(0:Nat))).mpr (h e d))

#print axioms twoInstance_eq_subst2821
#print axioms twoInstanceClosed2821
#print axioms twoInstanceStandard2821
#print axioms twoInstanceProof2821
end ATG.PAResearch.L2781
