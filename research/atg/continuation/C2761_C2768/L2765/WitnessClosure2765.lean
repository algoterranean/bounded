import WitnessConcat2765
namespace ATG.PAResearch.L2765
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

include P in
theorem witness_proof_append_trace {n a b y:A.α}
    (h:WitnessProofTraceRel A P n a b) (hnew:WitnessProofLocalRel A P (A.succ n) a b y):
    ∃r s,WitnessProofTraceRel A P (A.succ n) r s ∧ betaM A P r s (A.succ n)=y:=by
  obtain ⟨r,s,hp,hn⟩:=(expanded_beta A C).append a b n y
  refine ⟨r,s,?_,hn⟩
  intro k hk
  rcases (le_succ_cases A C _ _).mp hk with hle|rfl
  · rw [show betaM A P r s k=betaM A P a b k from hp k hle]
    exact witness_proof_local_transport A P id (fun _ hi=>hi)
      (fun i hi=>hp i (le_trans A C _ _ _ (lt_le A _ _ hi) hle)) (h k hle)
  · rw [show betaM A P r s (A.succ n)=y from hn]
    exact witness_proof_local_transport A P id (fun _ hi=>hi) (fun i hi=>hp i ((lt_succ_le A C _ _).mp hi)) hnew

include P in
theorem witness_provRel_MP {f g:A.α} (hf:WitnessProvRel A P (impM A f g)) (hg:WitnessProvRel A P f):
    WitnessProvRel A P g:=by
  obtain ⟨n,a,b,h1,he1⟩:=hf
  obtain ⟨q,d,e,h2,he2⟩:=hg
  obtain ⟨r,s,hcopy⟩:=copy_rel_exists A P n a b d e (A.succ q)
  let m:=A.add n (A.succ q)
  have ht:WitnessProofTraceRel A P m r s:=witness_proof_copy_trace A P n a b q d e r s h1 h2 hcopy
  have hm:shift A n q=m:=by unfold shift m;rw [succ_add A C,(C).addS]
  have hi:ltP A n (A.succ m):=(lt_succ_le A C _ _).mpr (add_ge_left A _ _)
  have hj:ltP A (shift A n q) (A.succ m):=by rw [hm];exact lt_self_succ A C _
  have hmp:WitnessProofLocalRel A P (A.succ m) r s g:=Or.inr (Or.inl
    ⟨n,shift A n q,f,hi,hj,(hcopy.1 n (le_refl A C _)).trans he1,
      (hcopy.2 q (lt_self_succ A C _)).trans he2⟩)
  obtain ⟨r',s',ht',he'⟩:=witness_proof_append_trace A P ht hmp
  exact ⟨A.succ m,r',s',ht',he'⟩

include P in
theorem witness_provRel_Gen {f:A.α} (hf:WitnessProvRel A P f):WitnessProvRel A P (allM A f):=by
  obtain ⟨n,a,b,h,he⟩:=hf
  have hnew:WitnessProofLocalRel A P (A.succ n) a b (allM A f):=
    Or.inr (Or.inr (Or.inl ⟨n,f,lt_self_succ A C _,he,rfl⟩))
  obtain ⟨r,s,ht,he⟩:=witness_proof_append_trace A P h hnew
  exact ⟨A.succ n,r,s,ht,he⟩

include P in
theorem witness_provRel_Contra {f g:A.α} (hf:WitnessProvRel A P (impM A f g)):
    WitnessProvRel A P (impM A (negM A g) (negM A f)):=by
  obtain ⟨n,a,b,h,he⟩:=hf
  have hnew:WitnessProofLocalRel A P (A.succ n) a b (impM A (negM A g) (negM A f)):=
    Or.inr (Or.inr (Or.inr ⟨n,f,g,lt_self_succ A C _,he,rfl⟩))
  obtain ⟨r,s,ht,he⟩:=witness_proof_append_trace A P h hnew
  exact ⟨A.succ n,r,s,ht,he⟩

noncomputable def witnessProvAt (t:PATerm):DFormula:=substF (oneMap t) WitnessProvTrace
noncomputable def witnessProvAtSigma (t:PATerm):Sigma (witnessProvAt t):=sigma_subst _ WitnessProvTrace_sigma

theorem witnessProvAt_model (ρ:A.Env)(t:PATerm):
    feval A ρ (witnessProvAt t)↔WitnessProvRel A P (teval A ρ t):=by
  rw [witnessProvAt,Arithmetic.substF_eval,WitnessProvTrace_model]
  rfl

-- Literal all-model semantic HBL2 for the new trace predicate. Both input
-- witnesses may be genuinely nonstandard, and the conclusion is an
-- internal beta-coded proof, not a standard numerical code.
include P in
theorem witness_trace_HBL2_semantic (ρ:A.Env)(f g:PATerm):
    feval A ρ (.imp (witnessProvAt (impT f g)) (.imp (witnessProvAt f) (witnessProvAt g))):=by
  change feval A ρ (witnessProvAt (impT f g))→feval A ρ (witnessProvAt f)→feval A ρ (witnessProvAt g)
  rw [witnessProvAt_model,witnessProvAt_model,witnessProvAt_model,impT_eval]
  exact witness_provRel_MP A P

include P in
theorem witness_trace_Gen_semantic (ρ:A.Env)(f:PATerm):
    feval A ρ (.imp (witnessProvAt f) (witnessProvAt (allT f))):=by
  change feval A ρ (witnessProvAt f)→feval A ρ (witnessProvAt (allT f))
  rw [witnessProvAt_model,witnessProvAt_model,allT_eval]
  exact witness_provRel_Gen A P

#print axioms witness_proof_append_trace
#print axioms witness_provRel_MP
#print axioms witness_provRel_Gen
#print axioms witness_provRel_Contra
#print axioms witness_trace_HBL2_semantic
#print axioms witness_trace_Gen_semantic
end ATG.PAResearch.L2765
