import FullFields3245
namespace ATG.PAResearch.L3245
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3237
open ATG.TwoSorted
open Arithmetic (beta)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem keepState3245(q b n T srcI target W V s h oa ob na nb wa wb i j:A.α)
    (H:PackedFields3245 A P q b n T srcI target W V s h oa ob na nb wa wb)
    (hi:leP A i T)(hne:i≠target)(hj:leP A j (sc M q)):
    (M).bit (stateAtI M q b n T i j) V↔(M).bit (stateAtI M q b n T i j) W:=by
  rw [stateAddr2973 A P]
  exact H.keep i j hi hne (lt_le_trans A C _ _ _ (stateOffBelow3245 A P q n T j hj) (by rw [widthExact2965 A P]; exact le_trans A C _ _ _ (headBaseLe2973 A P q n T) (add_ge_left A _ _)))
include P in
theorem keepInput3245(q b n T srcI target W V s h oa ob na nb wa wb i j:A.α)
    (H:PackedFields3245 A P q b n T srcI target W V s h oa ob na nb wa wb)
    (hi:leP A i T)(hne:i≠target)(hj:leP A j (sc M n)):
    (M).bit (inputAtI M q b n T i j) V↔(M).bit (inputAtI M q b n T i j) W:=by
  rw [inputAddr2973 A P]
  exact H.keep i _ hi hne (lt_le_trans A C _ _ _ (inputOffBelow3245 A P q n T j hj) (by rw [widthExact2965 A P]; exact le_trans A C _ _ _ (headBaseLe2973 A P q n T) (add_ge_left A _ _)))
include P in
theorem keepHead3245(q b n T srcI target W V s h oa ob na nb wa wb i j p:A.α)
    (H:PackedFields3245 A P q b n T srcI target W V s h oa ob na nb wa wb)
    (hi:leP A i T)(hne:i≠target)(hj:ltP A j (num M 5))(hp:leP A p T):
    (M).bit (headAtI M q b n T i j p) V↔(M).bit (headAtI M q b n T i j p) W:=by
  rw [headAddress3245 A P]
  exact H.keep i _ hi hne (headOffBound3245 A P q n T j p hj hp)
include P in
theorem keepCell3245(q b n T srcI target W V s h oa ob na nb wa wb i j p:A.α)
    (H:PackedFields3245 A P q b n T srcI target W V s h oa ob na nb wa wb)
    (hi:leP A i T)(hne:i≠target)(hj:ltP A j (num M 5))(hp:leP A p T):
    ((M).bit (cellAtI M q b n T i j p) V↔(M).bit (cellAtI M q b n T i j p) W)∧
    ((M).bit (sc M (cellAtI M q b n T i j p)) V↔(M).bit (sc M (cellAtI M q b n T i j p)) W):=by
  rw [cellLowAddress3245 A P,cellAddress3245 A P]
  exact ⟨H.keep i _ hi hne (cellOffBound3245 A P q n T j p A.zero hj hp (Or.inl rfl)),
    H.keep i _ hi hne (cellOffBound3245 A P q n T j p (oneA A) hj hp (Or.inr rfl))⟩

include P in
theorem pairTransport3245(W V x y a:A.α)
    (h0:(M).bit x W↔(M).bit y V)(h1:(M).bit (sc M x) W↔(M).bit (sc M y) V):
    pairAtI M W x a↔pairAtI M V y a:=by
  unfold pairAtI
  rw [h0,h1]

include P in
theorem packedWrite3245(q b n T srcI target W V s h oa ob na nb wa wb j:A.α)
    (H:PackedFields3245 A P q b n T srcI target W V s h oa ob na nb wa wb)
    (hj:ltP A j (num M 5))(hp:leP A (beta E oa ob j) T)(hw:leP A (beta E wa wb j) (num M 2)):
    pairAtI M V (cellAtI M q b n T target j (beta E oa ob j)) (beta E wa wb j):=by
  let p:=beta E oa ob j
  let w:=beta E wa wb j
  have h0:=H.cell j p A.zero hj hp (Or.inl rfl)
  have h1:=H.cell j p (oneA A) hj hp (Or.inr rfl)
  have he:(oneA A)≠A.zero:=(C).noZero _
  have hb0:(M).bit (cellAtI M q b n T target j p) V↔w=num M 2:=by
    rw [cellAddress3245 A P]
    simpa [p,w,WriteBitI3245,Ne.symm he] using h0
  have hb1:(M).bit (sc M (cellAtI M q b n T target j p)) V↔w=oneA A:=by
    rw [cellLowAddress3245 A P]
    simpa [p,w,WriteBitI3245,he] using h1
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
theorem packedUnchanged3245(q b n T srcI target W V s h oa ob na nb wa wb j p:A.α)
    (H:PackedFields3245 A P q b n T srcI target W V s h oa ob na nb wa wb)
    (hj:ltP A j (num M 5))(hp:leP A p T)(hne:p≠beta E oa ob j):
    ((M).bit (cellAtI M q b n T target j p) V↔(M).bit (cellAtI M q b n T srcI j p) W)∧
    ((M).bit (sc M (cellAtI M q b n T target j p)) V↔(M).bit (sc M (cellAtI M q b n T srcI j p)) W):=by
  rw [cellLowAddress3245 A P q b n T target j p,cellLowAddress3245 A P q b n T srcI j p,cellAddress3245 A P q b n T target j p,cellAddress3245 A P q b n T srcI j p]
  exact ⟨by simpa [hne] using H.cell j p A.zero hj hp (Or.inl rfl),
    by simpa [hne] using H.cell j p (oneA A) hj hp (Or.inr rfl)⟩
#print axioms keepState3245
#print axioms keepInput3245
#print axioms keepHead3245
#print axioms keepCell3245
#print axioms pairTransport3245
#print axioms packedWrite3245
#print axioms packedUnchanged3245
end ATG.PAResearch.L3245
