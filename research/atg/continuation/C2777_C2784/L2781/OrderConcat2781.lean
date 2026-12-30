import OrderTrace2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 3500000

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

-- Local rule witnesses are invariant when an embedding preserves prior
-- lookups and strict earlier-index comparisons. No global PR program
-- identity is used on nonstandard data.
theorem order_proof_local_transport {k a b k' r s y:A.α} (map:A.α→A.α)
    (hidx:∀i,ltP A i k→ltP A (map i) k')
    (hval:∀i,ltP A i k→betaM A P r s (map i)=betaM A P a b i)
    (h:OrderProofLocalRel A P k a b y):OrderProofLocalRel A P k' r s y:=by
  rcases h with h|h|h|h
  · exact Or.inl h
  · obtain ⟨i,j,f,hi,hj,he1,he2⟩:=h
    exact Or.inr (Or.inl ⟨map i,map j,f,hidx i hi,hidx j hj,(hval i hi).trans he1,(hval j hj).trans he2⟩)
  · obtain ⟨i,f,hi,he,hy⟩:=h
    exact Or.inr (Or.inr (Or.inl ⟨map i,f,hidx i hi,(hval i hi).trans he,hy⟩))
  · obtain ⟨i,f,g,hi,he,hy⟩:=h
    exact Or.inr (Or.inr (Or.inr ⟨map i,f,g,hidx i hi,(hval i hi).trans he,hy⟩))

include P in
theorem order_proof_copy_trace (n a b q d e r s:A.α)
    (hf:OrderProofTraceRel A P n a b) (hg:OrderProofTraceRel A P q d e)
    (hcopy:copyRel A P n a b d e (A.succ q) r s):
    OrderProofTraceRel A P (A.add n (A.succ q)) r s:=by
  intro k hk
  rcases shifted_index_decompose A P hk with h|⟨j,hj,rfl⟩
  · rw [hcopy.1 k h]
    exact order_proof_local_transport A P id (fun _ hi=>hi)
      (fun i hi=>hcopy.1 i (le_trans A C _ _ _ (lt_le A _ _ hi) h)) (hf k h)
  · rw [hcopy.2 j hj]
    exact order_proof_local_transport A P (shift A n)
      (fun i hi=>add_lt_mono_left A C _ _ _ hi)
      (fun i hi=>hcopy.2 i (lt_trans A C _ _ _ hi hj))
      (hg j ((lt_succ_le A C _ _).mp hj))

#print axioms order_proof_local_transport
#print axioms order_proof_copy_trace
end ATG.PAResearch.L2781
