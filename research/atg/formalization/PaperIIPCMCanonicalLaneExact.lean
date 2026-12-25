import PaperIIPCMCanonicalLaneRep
import PaperIIPCMLCCSourceBridge

/-! Soundness and completeness of the *canonical producer subset*,
including exact reconstruction of the physical supplied word. This
subset need not accept all alternate valid certificate encodings.
It contains every literal makeCert witness chosen in the PCM cover
argument and never accepts anything outside the original RLane. -/
namespace ATG.PaperII.PCMCanonicalLane
open PaperI.Native PCMKernelClosure PCMClockedChecker PCMEnum PCMClosure
open PCMRecordFields PCMRecordCompose PCMRecordHeadStep PCMRecordLocal
open PCMTraceDims PCMClocked PCMPayload ConePack PCMFixedLane

def laneInput (m:Nat) (F w:Word):Word:=encode [List.replicate m true,F,w]

theorem lane_fields (m:Nat) (F w:Word) :
    parameter (laneInput m F w)=List.replicate m true ∧
    formula (laneInput m F w)=F ∧ certificate (laneInput m F w)=w ∧
    base (laneInput m F w)=nth 4 w := by
  have h0:nth 0 (laneInput m F w)=List.replicate m true:=nth_encode _ _ (by simp)
  have h1:nth 1 (laneInput m F w)=F:=nth_encode _ _ (by simp)
  have h2:nth 2 (laneInput m F w)=w:=nth_encode _ _ (by simp)
  simp [parameter,unaryOf,formula,certificate,base,h0,h1,h2]

theorem permit_exact (r m:Nat) (F w:Word) :
    permitPred r (laneInput m F w)=PCMExecutable.permit S r m := by
  simp only [permitPred,(lane_fields m F w).1,List.length_replicate]

theorem query_exact (m:Nat) (F w:Word) :
    mark (queryRaw (laneInput m F w))=PCMChecker.queryInput m F (nth 4 w) := by
  obtain ⟨h0,h1,h2,h3⟩:=lane_fields m F w
  simp only [queryRaw,inner,h0,h1,h3,mark_pairRaw,PCMChecker.queryInput]

theorem q_exact (r m:Nat) (F w:Word) :
    qPred r (laneInput m F w)=Q r m F (nth 4 w) := by
  simp only [qPred,decisionRaw,query_exact,Q]

theorem witness_exact (j m:Nat) (F w:Word) :
    witnessAt j (laneInput m F w)=H j m := by
  simp only [witnessAt,(lane_fields m F w).1,searchRaw,H,PCMBatch.unaryInput]

theorem failures_exact (r m:Nat) (F w:Word) :
    failPred r (laneInput m F w)=true ↔ ∀ j,j<r→V F (H j m)=false := by
  simp only [failPred,List.all_eq_true,List.mem_range,failAt,verifyPair,left_pair,right_pair,
    (lane_fields m F w).2.1,witness_exact]
  constructor <;> intro h j hj
  · have he:=h j hj
    cases hv:V F (H j m) <;> simp_all
  · have he:=h j hj
    rw [he]
    rfl

theorem makeCert_mark (r m:Nat) (F base:Word) :
    mark (strip (makeCert r m F base))=makeCert r m F base := by
  unfold makeCert PCMCheckerWord.encodePayload
  obtain ⟨b,hb⟩:=PCMLCCSourceBridge.encoded_marked
    [(makePayload r m F base).ordinal,encode ((makePayload r m F base).members.map PCMCheckerWord.encodeCert),
     PCMCheckerWord.encodeCert (makePayload r m F base).acceptance,
     encode ((makePayload r m F base).failures.map PCMCheckerWord.encodeCert),(makePayload r m F base).baseCert]
  rw [hb]
  simp [strip,unmark_mark]

theorem produced_exact (r m:Nat) (F w:Word) :
    produced r (laneInput m F w)=makeCert r m F (nth 4 w) := by
  obtain ⟨h0,h1,h2,h3⟩:=lane_fields m F w
  simp only [produced,makeKernel,queryRaw,inner,h0,h1,h3,left_pair,right_pair,strip,unmark_mark,
    Option.getD_some,List.length_replicate]
  exact makeCert_mark r m F (nth 4 w)

theorem gate_exact (r m:Nat) (F w:Word) :
    canonicalGate r (laneInput m F w)=true ↔
    PCMExecutable.permit S r m=true ∧ Q r m F (nth 4 w)=true ∧
    (∀ j,j<r→V F (H j m)=false) ∧ w=makeCert r m F (nth 4 w) := by
  rw [canonicalGate,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    permit_exact,q_exact,failures_exact,eqW_exact,produced_exact,(lane_fields m F w).2.2.1]
  tauto

theorem canonical_sound (r m:Nat) (F w:Word)
    (h:canonicalGate r (laneInput m F w)=true) : RLane r m F w=true := by
  obtain ⟨hp,hq,hf,he⟩:=(gate_exact _ _ _ _).mp h
  rw [he]
  exact makeCert_lane r m F (nth 4 w) hp hq hf

theorem base_exact (r m:Nat) (F c:Word) :
    nth 4 (makeCert r m F c)=c := by
  unfold makeCert PCMCheckerWord.encodePayload
  exact nth_encode _ _ (by simp)

theorem canonical_complete (r m:Nat) (F c:Word)
    (hp:PCMExecutable.permit S r m=true) (hq:Q r m F c=true)
    (hf:∀ j,j<r→V F (H j m)=false) :
    canonicalGate r (laneInput m F (makeCert r m F c))=true := by
  apply (gate_exact _ _ _ _).mpr
  rw [base_exact]
  exact ⟨hp,hq,hf,rfl⟩

#print axioms lane_fields
#print axioms permit_exact
#print axioms query_exact
#print axioms q_exact
#print axioms witness_exact
#print axioms failures_exact
#print axioms makeCert_mark
#print axioms produced_exact
#print axioms gate_exact
#print axioms canonical_sound
#print axioms base_exact
#print axioms canonical_complete
end ATG.PaperII.PCMCanonicalLane
