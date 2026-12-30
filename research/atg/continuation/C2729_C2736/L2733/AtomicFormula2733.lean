import TermEval2733
namespace ATG.PAResearch.L2733
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Exact ABI for a bounded formula's atomic term: only the finitely many
-- free variable occurrences require numeric-code guards.
def termVars : PATerm→List Nat
  | .var i=>[i]
  | .zero=>[]
  | .succ t=>termVars t
  | .add s t=>termVars s++termVars t
  | .mul s t=>termVars s++termVars t

variable (A:Arithmetic.{0})(P:ModelsPA A)

theorem instantiatedCode_congr (σ τ:A.Env)(t:PATerm)(h:∀i∈termVars t,σ i=τ i):
    instantiatedCodeM A σ t=instantiatedCodeM A τ t:=by
  induction t with
  | var i=>exact h i (by simp [termVars])
  | zero=>rfl
  | succ t ih=>exact congrArg (succCodeM A) (ih h)
  | add s t ih jh=>
    exact congrArg₂ (addCodeM A) (ih (fun i hi=>h i (by simp [termVars,hi])))
      (jh (fun i hi=>h i (by simp [termVars,hi])))
  | mul s t ih jh=>
    exact congrArg₂ (mulCodeM A) (ih (fun i hi=>h i (by simp [termVars,hi])))
      (jh (fun i hi=>h i (by simp [termVars,hi])))

theorem instantiatedCode_standard (σ:Nat→Nat)(t:PATerm):
    instantiatedCodeM StandardNat (fun i=>gnumTerm (PATerm.numeral (σ i))) t=
      gnumTerm (substT (fun i=>PATerm.numeral (σ i)) t):=by
  induction t with
  | var _=>rfl
  | zero=>rfl
  | succ t ih=>exact congrArg (succCodeM StandardNat) ih
  | add s t ih jh=>exact congrArg₂ (addCodeM StandardNat) ih jh
  | mul s t ih jh=>exact congrArg₂ (mulCodeM StandardNat) ih jh

def variableGuardD (values codes:TS):List Nat→DFormula
  | []=>.eq .zero .zero
  | i::is=>dand (numeralAt (values i) (codes i)) (variableGuardD values codes is)
def variableGuardSigma (values codes:TS)(is:List Nat):Sigma (variableGuardD values codes is):=by
  induction is with
  | nil=>exact sigma_of_bounded (.eq _ _)
  | cons i is ih=>exact sigma_and (numeralAtSigma _ _) ih

theorem variableGuard_model (ρ:A.Env)(values codes:TS)(is:List Nat):
    feval A ρ (variableGuardD values codes is)↔
      ∀i∈is,NumRel A P (teval A ρ (values i)) (teval A ρ (codes i)):=by
  induction is with
  | nil=>simp [variableGuardD,Arithmetic.feval]
  | cons i is ih=>
    change feval A ρ (dand _ _)↔_
    simp only [Arithmetic.dand_eval,numeralAt_model A P,ih,List.mem_cons]
    constructor
    · rintro ⟨h0,hs⟩ j (rfl|hj)
      · exact h0
      · exact hs j hj
    · intro h
      exact ⟨h i (Or.inl rfl),fun j hj=>h j (Or.inr hj)⟩

theorem complete_env (ρ σ:A.Env)(is:List Nat)(h:∀i∈is,NumRel A P (ρ i) (σ i)):
    ∃τ:A.Env,(∀i,NumRel A P (ρ i) (τ i))∧∀i∈is,σ i=τ i:=by
  classical
  let τ:A.Env:=fun i=>if i∈is then σ i else Classical.choose (numRel_total A P (ρ i))
  refine ⟨τ,?_,?_⟩
  · intro i;unfold τ
    split
    · rename_i hi;exact h i hi
    · exact (Classical.choose_spec (numRel_total A P (ρ i))).1
  · intro i hi;unfold τ;simp [hi]

-- Literal truth-to-proof for each actual arithmetic atom with arbitrary
-- numerical parameter values, with finite variable guards and exact code
-- expressions. Standard formula equivalence alone is not used anywhere.
noncomputable def atomTruthProofD (values codes:TS)(s t:PATerm):DFormula:=
  let p:=DFormula.eq (substT values s) (substT values t)
  let c:=eqCodeT (instantiatedCodeT codes s) (instantiatedCodeT codes t)
  .imp (variableGuardD values codes (termVars s++termVars t))
    (dand (.imp p (eqProvAt c)) (.imp (.neg p) (eqProvAt (negT c))))

include P in
theorem atomic_truth_to_proof (ρ:A.Env)(values codes:TS)(s t:PATerm):
    feval A ρ (atomTruthProofD values codes s t):=by
  change feval A ρ (variableGuardD values codes (termVars s++termVars t))→feval A ρ (dand _ _)
  rw [variableGuard_model A P,Arithmetic.dand_eval]
  intro h
  let env:=Arithmetic.envT A ρ values
  let σ:=Arithmetic.envT A ρ codes
  obtain ⟨τ,hτ,hcon⟩:=complete_env A P env σ (termVars s++termVars t) h
  have hs:=instantiatedCode_congr A σ τ s (fun i hi=>hcon i (by simp [hi]))
  have ht:=instantiatedCode_congr A σ τ t (fun i hi=>hcon i (by simp [hi]))
  change ((teval A ρ (substT values s)=teval A ρ (substT values t))→
      feval A ρ (eqProvAt (eqCodeT (instantiatedCodeT codes s) (instantiatedCodeT codes t))))∧
    ((teval A ρ (substT values s)≠teval A ρ (substT values t))→
      feval A ρ (eqProvAt (negT (eqCodeT (instantiatedCodeT codes s) (instantiatedCodeT codes t)))))
  rw [Arithmetic.substT_eval,Arithmetic.substT_eval,eqProvAt_model A P,eqProvAt_model A P,eqCode_eval,
    instantiatedCode_eval,instantiatedCode_eval,negT_eval,eqCode_eval,instantiatedCode_eval,instantiatedCode_eval]
  change ((teval A env s=teval A env t)→EqProvRel A P (eqCodeM A (instantiatedCodeM A σ s) (instantiatedCodeM A σ t)))∧
    ((teval A env s≠teval A env t)→EqProvRel A P (negM A (eqCodeM A (instantiatedCodeM A σ s) (instantiatedCodeM A σ t))))
  rw [hs,ht]
  exact ⟨instantiated_eq_true A P env τ hτ s t,instantiated_eq_false A P env τ hτ s t⟩

#print axioms instantiatedCode_standard
#print axioms variableGuard_model
#print axioms complete_env
#print axioms atomic_truth_to_proof
end ATG.PAResearch.L2733
