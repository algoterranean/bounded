import PropStandard2741
namespace ATG.PAResearch.L2741
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Exact pure arithmetic quantifier-free formulas, no approximation.
inductive QF : DFormula→Type
| atom (s t:PATerm):QF (.eq s t)
| neg {p}:QF p→QF (.neg p)
| imp {p q}:QF p→QF q→QF (.imp p q)

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem prop_direct_leaf {c:A.α}(h:PropNewLeafRel A P c):PropProvRel A P c:=by
  obtain ⟨a,b,he⟩:=(expanded_beta A C).singleton c
  have hbeta:betaM A P a b A.zero=c:=he
  refine ⟨A.zero,a,b,?_,hbeta⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact Or.inl (hbeta ▸ h)

theorem prop_direct {u v c:A.α}(hu:PropGuard A P u)(hv:PropGuard A P v)
    (hc:c∈propProofLeavesM A u v):PropProvRel A P c:=
  prop_direct_leaf A P (Or.inr ⟨u,v,hu,hv,hc⟩)

theorem prop_double_neg {u:A.α}(hu:PropGuard A P u)(hp:PropProvRel A P u):
    PropProvRel A P (negM A (negM A u)):=
  prop_provRel_MP A P (prop_direct A P hu hu (by simp [propProofLeavesM])) hp

theorem prop_imp_true_right {u v:A.α}(hu:PropGuard A P u)(hv:PropGuard A P v)
    (hg:PropProvRel A P v):PropProvRel A P (impM A u v):=
  prop_provRel_MP A P (prop_direct A P hu hv (by simp [propProofLeavesM])) hg

theorem prop_imp_true_left {u v:A.α}(hu:PropGuard A P u)(hv:PropGuard A P v)
    (hf:PropProvRel A P (negM A u)):PropProvRel A P (impM A u v):=
  prop_provRel_MP A P (prop_direct A P hu hv (by simp [propProofLeavesM])) hf

theorem prop_imp_false {u v:A.α}(hu:PropGuard A P u)(hv:PropGuard A P v)
    (hf:PropProvRel A P u)(hg:PropProvRel A P (negM A v)):PropProvRel A P (negM A (impM A u v)):=
  prop_provRel_MP A P (prop_provRel_MP A P (prop_direct A P hu hv (by simp [propProofLeavesM])) hf) hg

def qfCodeM (σ:A.Env):{p:DFormula}→QF p→A.α
  | _,.atom s t=>eqCodeM A (instantiatedCodeM A σ s) (instantiatedCodeM A σ t)
  | _,.neg h=>negM A (qfCodeM σ h)
  | _,.imp h g=>impM A (qfCodeM σ h) (qfCodeM σ g)

def qfCodeT (σ:TS):{p:DFormula}→QF p→PATerm
  | _,.atom s t=>eqCodeT (instantiatedCodeT σ s) (instantiatedCodeT σ t)
  | _,.neg h=>negT (qfCodeT σ h)
  | _,.imp h g=>impT (qfCodeT σ h) (qfCodeT σ g)

def qfVars:{p:DFormula}→QF p→List Nat
  | _,.atom s t=>termVars s++termVars t
  | _,.neg h=>qfVars h
  | _,.imp h g=>qfVars h++qfVars g

theorem qfCode_eval (ρ:A.Env)(σ:TS){p:DFormula}(h:QF p):
    teval A ρ (qfCodeT σ h)=qfCodeM A (Arithmetic.envT A ρ σ) h:=by
  induction h with
  | atom s t=>
    change teval A ρ (eqCodeT (instantiatedCodeT σ s) (instantiatedCodeT σ t))=_
    rw [eqCode_eval,instantiatedCode_eval,instantiatedCode_eval];rfl
  | neg h ih=>exact congrArg (negM A) ih
  | imp h g ih jh=>exact congrArg₂ (impM A) ih jh

theorem qfCode_congr (σ τ:A.Env){p:DFormula}(h:QF p)
    (he:∀i∈qfVars h,σ i=τ i):qfCodeM A σ h=qfCodeM A τ h:=by
  induction h with
  | atom s t=>
    exact congrArg₂ (eqCodeM A) (instantiatedCode_congr A σ τ s (fun i hi=>he i (by simp [qfVars,hi])))
      (instantiatedCode_congr A σ τ t (fun i hi=>he i (by simp [qfVars,hi])))
  | neg h ih=>exact congrArg (negM A) (ih he)
  | imp h g ih jh=>
    exact congrArg₂ (impM A)
      (ih (fun i hi=>he i (by simp [qfVars,hi]))) (jh (fun i hi=>he i (by simp [qfVars,hi])))

theorem qf_guard (ρ σ:A.Env)(h:∀i,NumRel A P (ρ i) (σ i)){p:DFormula}(f:QF p):
    PropGuard A P (qfCodeM A σ f):=by
  induction f with
  | atom s t=>exact prop_guard_atom A P (instantiated_guard A P ρ σ h s) (instantiated_guard A P ρ σ h t)
  | neg h ih=>exact prop_guard_neg A P ih
  | imp h g ih jh=>exact prop_guard_imp A P ih jh

theorem qf_proof (ρ σ:A.Env)(h:∀i,NumRel A P (ρ i) (σ i)){p:DFormula}(f:QF p):
    (feval A ρ p→PropProvRel A P (qfCodeM A σ f))∧
    (¬feval A ρ p→PropProvRel A P (negM A (qfCodeM A σ f))):=by
  classical
  induction f with
  | atom s t=>
    exact ⟨fun he=>eqProv_embeds A P (instantiated_eq_true A P ρ σ h s t he),
      fun hn=>eqProv_embeds A P (instantiated_eq_false A P ρ σ h s t hn)⟩
  | @neg p f ih=>
    refine ⟨ih.2,?_⟩
    intro hn
    have hp:feval A ρ p:=Classical.byContradiction hn
    exact prop_double_neg A P (qf_guard A P ρ σ h f) (ih.1 hp)
  | @imp p q f g ih jh=>
    have gf:=qf_guard A P ρ σ h f
    have gg:=qf_guard A P ρ σ h g
    refine ⟨?_,?_⟩
    · intro ht
      by_cases hp:feval A ρ p
      · exact prop_imp_true_right A P gf gg (jh.1 (ht hp))
      · exact prop_imp_true_left A P gf gg (ih.2 hp)
    · intro hn
      have hnp:¬¬feval A ρ p:=fun hnp=>hn (fun hp=>False.elim (hnp hp))
      have hp:feval A ρ p:=Classical.byContradiction hnp
      have hq:¬feval A ρ q:=fun hq=>hn (fun _=>hq)
      exact prop_imp_false A P gf gg (ih.1 hp) (jh.2 hq)

theorem qfCode_standard (σ:Nat→Nat){p:DFormula}(h:QF p):
    qfCodeM StandardNat (fun i=>gnumTerm (PATerm.numeral (σ i))) h=
      gnumDF (substF (fun i=>PATerm.numeral (σ i)) p):=by
  induction h with
  | atom s t=>exact congrArg₂ (eqCodeM StandardNat) (instantiatedCode_standard σ s) (instantiatedCode_standard σ t)
  | neg h ih=>exact congrArg (negM StandardNat) ih
  | imp h g ih jh=>exact congrArg₂ (impM StandardNat) ih jh

-- The model truth-to-proof is itself a literal pure PA arithmetic formula.
noncomputable def qfTruthProofD (values codes:TS){p:DFormula}(f:QF p):DFormula:=
  let φ:=substF values p
  let c:=qfCodeT codes f
  .imp (variableGuardD values codes (qfVars f))
    (dand (.imp φ (propProvAt c)) (.imp (.neg φ) (propProvAt (negT c))))

include P in
theorem qf_truth_to_proof (ρ:A.Env)(values codes:TS){p:DFormula}(f:QF p):
    feval A ρ (qfTruthProofD values codes f):=by
  change feval A ρ (variableGuardD values codes (qfVars f))→feval A ρ (dand _ _)
  rw [variableGuard_model A P,Arithmetic.dand_eval]
  intro h
  let env:=Arithmetic.envT A ρ values
  let σ:=Arithmetic.envT A ρ codes
  obtain ⟨τ,hτ,hcon⟩:=complete_env A P env σ (qfVars f) h
  have hc:=qfCode_congr A σ τ f hcon
  change (feval A ρ (substF values p)→feval A ρ (propProvAt (qfCodeT codes f)))∧
    (¬feval A ρ (substF values p)→feval A ρ (propProvAt (negT (qfCodeT codes f))))
  rw [Arithmetic.substF_eval,propProvAt_model A P,propProvAt_model A P,
    qfCode_eval,negT_eval,qfCode_eval]
  change (feval A env p→PropProvRel A P (qfCodeM A σ f))∧
    (¬feval A env p→PropProvRel A P (negM A (qfCodeM A σ f)))
  rw [hc]
  exact qf_proof A P env τ hτ f

#print axioms prop_direct
#print axioms prop_double_neg
#print axioms prop_imp_true_right
#print axioms prop_imp_true_left
#print axioms prop_imp_false
#print axioms qfCode_eval
#print axioms qf_guard
#print axioms qf_proof
#print axioms qfCode_standard
#print axioms qf_truth_to_proof
end ATG.PAResearch.L2741
