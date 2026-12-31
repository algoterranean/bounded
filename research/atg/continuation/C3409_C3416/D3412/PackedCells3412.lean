import SearchPack3404
namespace ATG.PAResearch.D3412
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3237
open ATG.PAResearch.L3245 ATG.PAResearch.Z3379 ATG.PAResearch.D3404
open ATG.TwoSorted
open Arithmetic (beta)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem packedWrite3412(q b n T srcI target W V s h oa ob na nb wa wb oldL newL act j:A.α)
    (H:SearchPacked3404 A P q b n T srcI target W V s h oa ob na nb wa wb oldL newL act)
    (hj:ltP A j (num M 2))(hp:leP A (beta E oa ob j) T)(hw:leP A (beta E wa wb j) (num M 2)):
    pairAtI M V (sCellAt M q b n T target j (beta E oa ob j)) (beta E wa wb j):=by
  let p:=beta E oa ob j
  let w:=beta E wa wb j
  have h0:=H.cell j p A.zero hj hp (by rw [numTwo2965 A P];exact succ_pos A C _)
  have h1:=H.cell j p (oneA A) hj hp (by rw [numTwo2965 A P];exact lt_self_succ A C _)
  have he:(oneA A)≠A.zero:=(C).noZero _
  have hb0:(M).bit (sCellAt M q b n T target j p) V↔w=num M 2:=by
    rw [cellHighSearch3404 A P]
    simpa [p,w,WriteBitI3404,Ne.symm he] using h0
  have hb1:(M).bit (sc M (sCellAt M q b n T target j p)) V↔w=oneA A:=by
    rw [cellLowSearch3404 A P]
    simpa [p,w,WriteBitI3404,he] using h1
  obtain ⟨k,hk,hw'⟩:=finiteIndex2973 A P w 2 hw
  have hcases:k=0∨k=1∨k=2:=by omega
  have hz2:A.zero≠num M 2:=by rw [numSucc2973 A P 1];exact Ne.symm ((C).noZero _)
  have h12:oneA A≠num M 2:=by rw [numTwo2965 A P];intro he;have hh:=lt_self_succ A C (oneA A);change oneA A=A.succ (oneA A) at he;rw [←he] at hh;exact ATG.PAResearch.L2525.lt_irrefl A C _ hh
  rcases hcases with rfl|rfl|rfl
  · exact Or.inl ⟨hw',fun hb=>hz2 (hw'.symm.trans (hb0.mp hb)),fun hb=>Ne.symm he (hw'.symm.trans (hb1.mp hb))⟩
  · have heq:w=oneA A:=hw'.trans (zero_add A C _)
    exact Or.inr (Or.inl ⟨heq,fun hb=>h12 (heq.symm.trans (hb0.mp hb)),hb1.mpr heq⟩)
  · exact Or.inr (Or.inr ⟨hw',hb0.mpr hw',fun hb=>h12 ((hb1.mp hb).symm.trans hw')⟩)
include P in
theorem packedUnchanged3412(q b n T srcI target W V s h oa ob na nb wa wb oldL newL act j p:A.α)
    (H:SearchPacked3404 A P q b n T srcI target W V s h oa ob na nb wa wb oldL newL act)
    (hj:ltP A j (num M 2))(hp:leP A p T)(hne:p≠beta E oa ob j):
    ((M).bit (sCellAt M q b n T target j p) V↔(M).bit (sCellAt M q b n T srcI j p) W)∧
    ((M).bit (sc M (sCellAt M q b n T target j p)) V↔(M).bit (sc M (sCellAt M q b n T srcI j p)) W):=by
  rw [cellLowSearch3404 A P q b n T target j p,cellLowSearch3404 A P q b n T srcI j p,cellHighSearch3404 A P q b n T target j p,cellHighSearch3404 A P q b n T srcI j p]
  exact ⟨by simpa [hne] using H.cell j p A.zero hj hp (by rw [numTwo2965 A P];exact succ_pos A C _),
    by simpa [hne] using H.cell j p (oneA A) hj hp (by rw [numTwo2965 A P];exact lt_self_succ A C _)⟩
#print axioms packedWrite3412
#print axioms packedUnchanged3412
end ATG.PAResearch.D3412
