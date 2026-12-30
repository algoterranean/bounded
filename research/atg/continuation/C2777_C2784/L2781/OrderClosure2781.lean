import OrderConcat2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

include P in
theorem order_proof_append_trace {n a b y:A.α}
    (h:OrderProofTraceRel A P n a b) (hnew:OrderProofLocalRel A P (A.succ n) a b y):
    ∃r s,OrderProofTraceRel A P (A.succ n) r s ∧ betaM A P r s (A.succ n)=y:=by
  obtain ⟨r,s,hp,hn⟩:=(expanded_beta A C).append a b n y
  refine ⟨r,s,?_,hn⟩
  intro k hk
  rcases (le_succ_cases A C _ _).mp hk with hle|rfl
  · rw [show betaM A P r s k=betaM A P a b k from hp k hle]
    exact order_proof_local_transport A P id (fun _ hi=>hi)
      (fun i hi=>hp i (le_trans A C _ _ _ (lt_le A _ _ hi) hle)) (h k hle)
  · rw [show betaM A P r s (A.succ n)=y from hn]
    exact order_proof_local_transport A P id (fun _ hi=>hi) (fun i hi=>hp i ((lt_succ_le A C _ _).mp hi)) hnew

include P in
theorem order_provRel_MP {f g:A.α} (hf:OrderProvRel A P (impM A f g)) (hg:OrderProvRel A P f):
    OrderProvRel A P g:=by
  obtain ⟨n,a,b,h1,he1⟩:=hf
  obtain ⟨q,d,e,h2,he2⟩:=hg
  obtain ⟨r,s,hcopy⟩:=copy_rel_exists A P n a b d e (A.succ q)
  let m:=A.add n (A.succ q)
  have ht:OrderProofTraceRel A P m r s:=order_proof_copy_trace A P n a b q d e r s h1 h2 hcopy
  have hm:shift A n q=m:=by unfold shift m;rw [succ_add A C,(C).addS]
  have hi:ltP A n (A.succ m):=(lt_succ_le A C _ _).mpr (add_ge_left A _ _)
  have hj:ltP A (shift A n q) (A.succ m):=by rw [hm];exact lt_self_succ A C _
  have hmp:OrderProofLocalRel A P (A.succ m) r s g:=Or.inr (Or.inl
    ⟨n,shift A n q,f,hi,hj,(hcopy.1 n (le_refl A C _)).trans he1,
      (hcopy.2 q (lt_self_succ A C _)).trans he2⟩)
  obtain ⟨r',s',ht',he'⟩:=order_proof_append_trace A P ht hmp
  exact ⟨A.succ m,r',s',ht',he'⟩

include P in
theorem order_provRel_Gen {f:A.α} (hf:OrderProvRel A P f):OrderProvRel A P (allM A f):=by
  obtain ⟨n,a,b,h,he⟩:=hf
  have hnew:OrderProofLocalRel A P (A.succ n) a b (allM A f):=
    Or.inr (Or.inr (Or.inl ⟨n,f,lt_self_succ A C _,he,rfl⟩))
  obtain ⟨r,s,ht,he⟩:=order_proof_append_trace A P h hnew
  exact ⟨A.succ n,r,s,ht,he⟩

include P in
theorem order_provRel_Contra {f g:A.α} (hf:OrderProvRel A P (impM A f g)):
    OrderProvRel A P (impM A (negM A g) (negM A f)):=by
  obtain ⟨n,a,b,h,he⟩:=hf
  have hnew:OrderProofLocalRel A P (A.succ n) a b (impM A (negM A g) (negM A f)):=
    Or.inr (Or.inr (Or.inr ⟨n,f,g,lt_self_succ A C _,he,rfl⟩))
  obtain ⟨r,s,ht,he⟩:=order_proof_append_trace A P h hnew
  exact ⟨A.succ n,r,s,ht,he⟩

noncomputable def orderProvAt (t:PATerm):DFormula:=substF (oneMap t) OrderProvTrace
noncomputable def orderProvAtSigma (t:PATerm):Sigma (orderProvAt t):=sigma_subst _ OrderProvTrace_sigma

theorem orderProvAt_model (ρ:A.Env)(t:PATerm):
    feval A ρ (orderProvAt t)↔OrderProvRel A P (teval A ρ t):=by
  rw [orderProvAt,Arithmetic.substF_eval,OrderProvTrace_model]
  rfl

-- Literal all-model semantic HBL2 for the new trace predicate. Both input
-- witnesses may be genuinely nonstandard, and the conclusion is an
-- internal beta-coded proof, not a standard numerical code.
include P in
theorem order_trace_HBL2_semantic (ρ:A.Env)(f g:PATerm):
    feval A ρ (.imp (orderProvAt (impT f g)) (.imp (orderProvAt f) (orderProvAt g))):=by
  change feval A ρ (orderProvAt (impT f g))→feval A ρ (orderProvAt f)→feval A ρ (orderProvAt g)
  rw [orderProvAt_model,orderProvAt_model,orderProvAt_model,impT_eval]
  exact order_provRel_MP A P

include P in
theorem order_trace_Gen_semantic (ρ:A.Env)(f:PATerm):
    feval A ρ (.imp (orderProvAt f) (orderProvAt (allT f))):=by
  change feval A ρ (orderProvAt f)→feval A ρ (orderProvAt (allT f))
  rw [orderProvAt_model,orderProvAt_model,allT_eval]
  exact order_provRel_Gen A P

#print axioms order_proof_append_trace
#print axioms order_provRel_MP
#print axioms order_provRel_Gen
#print axioms order_provRel_Contra
#print axioms order_trace_HBL2_semantic
#print axioms order_trace_Gen_semantic
end ATG.PAResearch.L2781
