import SubConcat2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

include P in
theorem sub_proof_append_trace {n a b y:A.α}
    (h:SubProofTraceRel A P n a b) (hnew:SubProofLocalRel A P (A.succ n) a b y):
    ∃r s,SubProofTraceRel A P (A.succ n) r s ∧ betaM A P r s (A.succ n)=y:=by
  obtain ⟨r,s,hp,hn⟩:=(expanded_beta A C).append a b n y
  refine ⟨r,s,?_,hn⟩
  intro k hk
  rcases (le_succ_cases A C _ _).mp hk with hle|rfl
  · rw [show betaM A P r s k=betaM A P a b k from hp k hle]
    exact sub_proof_local_transport A P id (fun _ hi=>hi)
      (fun i hi=>hp i (le_trans A C _ _ _ (lt_le A _ _ hi) hle)) (h k hle)
  · rw [show betaM A P r s (A.succ n)=y from hn]
    exact sub_proof_local_transport A P id (fun _ hi=>hi) (fun i hi=>hp i ((lt_succ_le A C _ _).mp hi)) hnew

include P in
theorem sub_provRel_MP {f g:A.α} (hf:SubProvRel A P (impM A f g)) (hg:SubProvRel A P f):
    SubProvRel A P g:=by
  obtain ⟨n,a,b,h1,he1⟩:=hf
  obtain ⟨q,d,e,h2,he2⟩:=hg
  obtain ⟨r,s,hcopy⟩:=copy_rel_exists A P n a b d e (A.succ q)
  let m:=A.add n (A.succ q)
  have ht:SubProofTraceRel A P m r s:=sub_proof_copy_trace A P n a b q d e r s h1 h2 hcopy
  have hm:shift A n q=m:=by unfold shift m;rw [succ_add A C,(C).addS]
  have hi:ltP A n (A.succ m):=(lt_succ_le A C _ _).mpr (add_ge_left A _ _)
  have hj:ltP A (shift A n q) (A.succ m):=by rw [hm];exact lt_self_succ A C _
  have hmp:SubProofLocalRel A P (A.succ m) r s g:=Or.inr (Or.inl
    ⟨n,shift A n q,f,hi,hj,(hcopy.1 n (le_refl A C _)).trans he1,
      (hcopy.2 q (lt_self_succ A C _)).trans he2⟩)
  obtain ⟨r',s',ht',he'⟩:=sub_proof_append_trace A P ht hmp
  exact ⟨A.succ m,r',s',ht',he'⟩

include P in
theorem sub_provRel_Gen {f:A.α} (hf:SubProvRel A P f):SubProvRel A P (allM A f):=by
  obtain ⟨n,a,b,h,he⟩:=hf
  have hnew:SubProofLocalRel A P (A.succ n) a b (allM A f):=
    Or.inr (Or.inr (Or.inl ⟨n,f,lt_self_succ A C _,he,rfl⟩))
  obtain ⟨r,s,ht,he⟩:=sub_proof_append_trace A P h hnew
  exact ⟨A.succ n,r,s,ht,he⟩

include P in
theorem sub_provRel_Contra {f g:A.α} (hf:SubProvRel A P (impM A f g)):
    SubProvRel A P (impM A (negM A g) (negM A f)):=by
  obtain ⟨n,a,b,h,he⟩:=hf
  have hnew:SubProofLocalRel A P (A.succ n) a b (impM A (negM A g) (negM A f)):=
    Or.inr (Or.inr (Or.inr ⟨n,f,g,lt_self_succ A C _,he,rfl⟩))
  obtain ⟨r,s,ht,he⟩:=sub_proof_append_trace A P h hnew
  exact ⟨A.succ n,r,s,ht,he⟩

noncomputable def subProvAt (t:PATerm):DFormula:=substF (oneMap t) SubProvTrace
noncomputable def subProvAtSigma (t:PATerm):Sigma (subProvAt t):=sigma_subst _ SubProvTrace_sigma

theorem subProvAt_model (ρ:A.Env)(t:PATerm):
    feval A ρ (subProvAt t)↔SubProvRel A P (teval A ρ t):=by
  rw [subProvAt,Arithmetic.substF_eval,SubProvTrace_model]
  rfl

-- Literal all-model semantic HBL2 for the new trace predicate. Both input
-- witnesses may be genuinely nonstandard, and the conclusion is an
-- internal beta-coded proof, not a standard numerical code.
include P in
theorem sub_trace_HBL2_semantic (ρ:A.Env)(f g:PATerm):
    feval A ρ (.imp (subProvAt (impT f g)) (.imp (subProvAt f) (subProvAt g))):=by
  change feval A ρ (subProvAt (impT f g))→feval A ρ (subProvAt f)→feval A ρ (subProvAt g)
  rw [subProvAt_model,subProvAt_model,subProvAt_model,impT_eval]
  exact sub_provRel_MP A P

include P in
theorem sub_trace_Gen_semantic (ρ:A.Env)(f:PATerm):
    feval A ρ (.imp (subProvAt f) (subProvAt (allT f))):=by
  change feval A ρ (subProvAt f)→feval A ρ (subProvAt (allT f))
  rw [subProvAt_model,subProvAt_model,allT_eval]
  exact sub_provRel_Gen A P

#print axioms sub_proof_append_trace
#print axioms sub_provRel_MP
#print axioms sub_provRel_Gen
#print axioms sub_provRel_Contra
#print axioms sub_trace_HBL2_semantic
#print axioms sub_trace_Gen_semantic
end ATG.PAResearch.L2781
