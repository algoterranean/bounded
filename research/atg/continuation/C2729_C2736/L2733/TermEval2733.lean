import EqSynthesis2733
namespace ATG.PAResearch.L2733
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

-- Historical syntax code of an arbitrary fixed finite term, with its free
-- variables replaced by internal numeral codes. Arithmetic on model codes
-- is literal polynomial syntax construction, not standard computation transfer.
def instantiatedCodeM (σ:A.Env):PATerm→A.α
  | .var i=>σ i
  | .zero=>zeroCodeM A
  | .succ t=>succCodeM A (instantiatedCodeM σ t)
  | .add s t=>addCodeM A (instantiatedCodeM σ s) (instantiatedCodeM σ t)
  | .mul s t=>mulCodeM A (instantiatedCodeM σ s) (instantiatedCodeM σ t)

def instantiatedCodeT (σ:TS):PATerm→PATerm
  | .var i=>σ i
  | .zero=>zeroCodeT
  | .succ t=>succCodeT (instantiatedCodeT σ t)
  | .add s t=>addCodeT (instantiatedCodeT σ s) (instantiatedCodeT σ t)
  | .mul s t=>mulCodeT (instantiatedCodeT σ s) (instantiatedCodeT σ t)

theorem instantiatedCode_eval (ρ:A.Env)(σ:TS)(t:PATerm):
    teval A ρ (instantiatedCodeT σ t)=instantiatedCodeM A (Arithmetic.envT A ρ σ) t:=by
  induction t with
  | var i=>rfl
  | zero=>rfl
  | succ t ih=>exact congrArg (succCodeM A) ih
  | add t s ih jh=>exact congrArg₂ (addCodeM A) ih jh
  | mul t s ih jh=>exact congrArg₂ (mulCodeM A) ih jh

theorem instantiated_guard (ρ σ:A.Env)(h:∀i,NumRel A P (ρ i) (σ i))(t:PATerm):
    TermGuard A P (instantiatedCodeM A σ t):=by
  induction t with
  | var i=>exact numeral_guard A P (h i)
  | zero=>exact guard_zero A P
  | succ t ih=>exact guard_succ A P ih
  | add s t ih jh=>exact guard_add A P ih jh
  | mul s t ih jh=>exact guard_mul A P ih jh

theorem instantiated_eval (ρ σ:A.Env)(h:∀i,NumRel A P (ρ i) (σ i))(t:PATerm)(u:A.α)
    (hu:NumRel A P (teval A ρ t) u):EqProvRel A P (eqCodeM A (instantiatedCodeM A σ t) u):=by
  induction t generalizing u with
  | var i=>
    have he:u=σ i:=numRel_same A P hu (h i)
    change EqProvRel A P (eqCodeM A (σ i) u)
    rw [he]
    exact eq_refl A P (numeral_guard A P (h i))
  | zero=>
    have he:u=zeroCodeM A:=(numRel_zero A P u).mp hu
    change EqProvRel A P (eqCodeM A (zeroCodeM A) u)
    rw [he]
    exact eq_refl A P (guard_zero A P)
  | succ t ih=>
    obtain ⟨v,hv,he⟩:=(numRel_succ A P (teval A ρ t) u).mp hu
    change EqProvRel A P (eqCodeM A (succCodeM A (instantiatedCodeM A σ t)) u)
    rw [he]
    exact eq_succ A P (instantiated_guard A P ρ σ h t) (numeral_guard A P hv) (ih v hv)
  | add s t ih jh=>
    obtain ⟨v,hv,_⟩:=numRel_total A P (teval A ρ s)
    obtain ⟨w,hw,_⟩:=numRel_total A P (teval A ρ t)
    have gs:=instantiated_guard A P ρ σ h s
    have gt:=instantiated_guard A P ρ σ h t
    have gv:=numeral_guard A P hv
    have gw:=numeral_guard A P hw
    have gu:=numeral_guard A P hu
    have p:=eq_addL A P gs gv gt (ih v hv)
    have q:=eq_addR A P gt gw gv (jh w hw)
    have z:=internal_add_eval A P hv hw hu
    exact eq_trans A P (guard_add A P gs gt) (guard_add A P gv gt) gu p
      (eq_trans A P (guard_add A P gv gt) (guard_add A P gv gw) gu q z)
  | mul s t ih jh=>
    obtain ⟨v,hv,_⟩:=numRel_total A P (teval A ρ s)
    obtain ⟨w,hw,_⟩:=numRel_total A P (teval A ρ t)
    have gs:=instantiated_guard A P ρ σ h s
    have gt:=instantiated_guard A P ρ σ h t
    have gv:=numeral_guard A P hv
    have gw:=numeral_guard A P hw
    have gu:=numeral_guard A P hu
    have p:=eq_mulL A P gs gv gt (ih v hv)
    have q:=eq_mulR A P gt gw gv (jh w hw)
    have z:=internal_mul_eval A P hv hw hu
    exact eq_trans A P (guard_mul A P gs gt) (guard_mul A P gv gt) gu p
      (eq_trans A P (guard_mul A P gv gt) (guard_mul A P gv gw) gu q z)

theorem eq_neq_sym {u v:A.α}(gu:TermGuard A P u)(gv:TermGuard A P v)
    (hp:EqProvRel A P (negM A (eqCodeM A u v))):EqProvRel A P (negM A (eqCodeM A v u)):=by
  have h:EqProvRel A P (impM A (eqCodeM A v u) (eqCodeM A u v)):=
    eq_direct A P gv gu gv (by simp [eqLeavesM])
  exact eq_provRel_MP A P (eq_provRel_Contra A P h) hp

theorem neq_transport_left {u v w:A.α}(gu:TermGuard A P u)(gv:TermGuard A P v)(gw:TermGuard A P w)
    (he:EqProvRel A P (eqCodeM A u v))(hn:EqProvRel A P (negM A (eqCodeM A u w))):
    EqProvRel A P (negM A (eqCodeM A v w)):=by
  have h:EqProvRel A P (impM A (eqCodeM A u v)
      (impM A (eqCodeM A v w) (eqCodeM A u w))):=
    eq_direct A P gu gv gw (by simp [eqLeavesM])
  exact eq_provRel_MP A P (eq_provRel_Contra A P (eq_provRel_MP A P h he)) hn

-- Full atomic equality truth-to-proof for arbitrary fixed terms and
-- arbitrary model environments with internal numeral substitution.
theorem instantiated_eq_true (ρ σ:A.Env)(h:∀i,NumRel A P (ρ i) (σ i))(s t:PATerm)
    (he:teval A ρ s=teval A ρ t):
    EqProvRel A P (eqCodeM A (instantiatedCodeM A σ s) (instantiatedCodeM A σ t)):=by
  obtain ⟨u,hu,_⟩:=numRel_total A P (teval A ρ s)
  have hv:NumRel A P (teval A ρ t) u:=he ▸ hu
  have gs:=instantiated_guard A P ρ σ h s
  have gt:=instantiated_guard A P ρ σ h t
  have gu:=numeral_guard A P hu
  exact eq_trans A P gs gu gt (instantiated_eval A P ρ σ h s u hu)
    (eq_sym A P gt gu (instantiated_eval A P ρ σ h t u hv))

theorem instantiated_eq_false (ρ σ:A.Env)(h:∀i,NumRel A P (ρ i) (σ i))(s t:PATerm)
    (he:teval A ρ s≠teval A ρ t):
    EqProvRel A P (negM A (eqCodeM A (instantiatedCodeM A σ s) (instantiatedCodeM A σ t))):=by
  obtain ⟨u,hu,_⟩:=numRel_total A P (teval A ρ s)
  obtain ⟨v,hv,_⟩:=numRel_total A P (teval A ρ t)
  have gs:=instantiated_guard A P ρ σ h s
  have gt:=instantiated_guard A P ρ σ h t
  have gu:=numeral_guard A P hu
  have gv:=numeral_guard A P hv
  have hneq:=priorProv_embeds A P (internal_eq_false A P hu hv he)
  have hs:=eq_sym A P gs gu (instantiated_eval A P ρ σ h s u hu)
  have ht:=eq_sym A P gt gv (instantiated_eval A P ρ σ h t v hv)
  have p:=neq_transport_left A P gu gs gv hs hneq
  have q:=eq_neq_sym A P gs gv p
  have z:=neq_transport_left A P gv gt gs ht q
  exact eq_neq_sym A P gt gs z

#print axioms instantiatedCode_eval
#print axioms instantiated_guard
#print axioms instantiated_eval
#print axioms eq_neq_sym
#print axioms neq_transport_left
#print axioms instantiated_eq_true
#print axioms instantiated_eq_false
end ATG.PAResearch.L2733
