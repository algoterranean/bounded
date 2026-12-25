import PaperIIPCMClockExactEndpoints
import PaperIIPCMDescriptor
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMFullClockFront
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack PCMRecordCompose
open PCMRecordHeadStep PCMClockIndexed PCMClockExactEndpoints

/-- Raw input [encoded routine, physical F, encoded supplied certificate].
Degree is the length of the routine's degree word + 1, not a binary
power expansion. The exact-clock cap is |time field|+1. -/
def certWord (w:Word):Word:=nth 2 w
def timeWord (w:Word):Word:=nth 0 (certWord w)
def degreeWord (w:Word):Word:=nth 1 (certWord w)
def clockWord (w:Word):Word:=nth 3 (certWord w)
def expectedDegree (w:Word):Word:=List.replicate (nth 1 (nth 0 w)).length true++[true]
def baseWord (w:Word):Word:=List.replicate (nth 1 w).length true++[true]
def capWord (w:Word):Word:=List.replicate (timeWord w).length true++[true]

theorem certWord_rep:WRep certWord:=nth_rep 2
theorem timeWord_rep:WRep timeWord:=
  PCMWordCompFull.wordComp (nth 0) certWord (nth_rep 0) certWord_rep
theorem degreeWord_rep:WRep degreeWord:=
  PCMWordCompFull.wordComp (nth 1) certWord (nth_rep 1) certWord_rep
theorem clockWord_rep:WRep clockWord:=
  PCMWordCompFull.wordComp (nth 3) certWord (nth_rep 3) certWord_rep
theorem expectedDegree_rep:WRep expectedDegree:=by
  have hi:=compose_nth_rep 1 0
  have hu:=PCMWordCompFull.wordComp (fun w=>List.replicate w.length true) _ ProducerBasic.unary_rep hi
  exact ProducerClockFields.append_rep _ _ hu (ProducerBasic.const_rep [true])
theorem baseWord_rep:WRep baseWord:=by
  have hu:=PCMWordCompFull.wordComp (fun w=>List.replicate w.length true) (nth 1) ProducerBasic.unary_rep (nth_rep 1)
  exact ProducerClockFields.append_rep _ _ hu (ProducerBasic.const_rep [true])
theorem capWord_rep:WRep capWord:=by
  have hu:=PCMWordCompFull.wordComp (fun w=>List.replicate w.length true) timeWord ProducerBasic.unary_rep timeWord_rep
  exact ProducerClockFields.append_rep _ _ hu (ProducerBasic.const_rep [true])

def metadata (w:Word):Bool:=
  PCMCertFront1057.shape (certWord w) &&
  !(timeWord w==[]) && eqW degreeWord expectedDegree w

theorem metadata_rep:BRep metadata:=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMBooleanComp.boolComp _ _ PCMCertFront1057.shape_rep certWord_rep)
      (PCMBooleanClosure.complement _ (PCMBooleanComp.boolComp _ _ (eqConst_rep []) timeWord_rep)))
    (eqW_rep _ _ degreeWord_rep expectedDegree_rep)

def endpointInput : Word→Word:=packFields [baseWord,capWord,clockWord,degreeWord]
theorem endpointInput_rep:WRep endpointInput := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact baseWord_rep
  · exact capWord_rep
  · exact clockWord_rep
  · exact degreeWord_rep

def front (w:Word):Bool:=metadata w && exactEndpoints (endpointInput w)
theorem front_rep:BRep front:=
  PCMConjunctionFull.conjunction _ _ metadata_rep
    (PCMBooleanComp.boolComp exactEndpoints endpointInput exactEndpoints_rep endpointInput_rep)

/-- Dynamic indexed pair-check input: literal paired original record and
any unary index word. No hidden evaluation of all indices yet. -/
def adjacentInput (w:Word):Word:=packFields
  [fun w=>baseWord (left w),fun w=>capWord (left w),fun w=>clockWord (left w),right] w
theorem adjacentInput_rep:WRep adjacentInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact PCMWordCompFull.wordComp baseWord left baseWord_rep PCMLeft.left_rep
  · exact PCMWordCompFull.wordComp capWord left capWord_rep PCMLeft.left_rep
  · exact PCMWordCompFull.wordComp clockWord left clockWord_rep PCMLeft.left_rep
  · exact PCMRight.right_rep

def indexed (w:Word):Bool:=adjacent (adjacentInput w)
theorem indexed_rep:BRep indexed:=
  PCMBooleanComp.boolComp adjacent adjacentInput adjacent_rep adjacentInput_rep

def suppliedClock (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert):Word :=
  encode [PCMEnum.encodeRoutine r,F,PCMCheckerWord.encodeCert c]

theorem supplied_fields (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert):
    let w:=suppliedClock r F c
    certWord w=PCMCheckerWord.encodeCert c ∧
    timeWord w=c.time ∧ degreeWord w=c.degree ∧ clockWord w=encode c.clock ∧
    expectedDegree w=List.replicate r.degree true ∧
    baseWord w=List.replicate (PCMClocked.base F) true ∧
    capWord w=List.replicate (PCMNativeCert.tau c+1) true:=by
  dsimp only
  let w:=suppliedClock r F c
  have h0:nth 0 w=PCMEnum.encodeRoutine r:=nth_encode _ _ (by simp)
  have h1:nth 1 w=F:=nth_encode _ _ (by simp)
  have h2:nth 2 w=PCMCheckerWord.encodeCert c:=nth_encode _ _ (by simp)
  have hr:nth 1 (PCMEnum.encodeRoutine r)=r.degreeWord:=nth_encode _ _ (by simp)
  have ht:nth 0 (PCMCheckerWord.encodeCert c)=c.time:=nth_encode _ _ (by simp)
  have hd:nth 1 (PCMCheckerWord.encodeCert c)=c.degree:=nth_encode _ _ (by simp)
  have hc:nth 3 (PCMCheckerWord.encodeCert c)=encode c.clock:=nth_encode _ _ (by simp)
  change certWord w=_ ∧ timeWord w=_ ∧ degreeWord w=_ ∧ clockWord w=_ ∧ expectedDegree w=_ ∧ baseWord w=_ ∧ capWord w=_
  simp [certWord,timeWord,degreeWord,clockWord,expectedDegree,baseWord,capWord,h0,h1,h2,hr,ht,hd,hc,
    PCMEnum.Routine.degree,PCMClocked.base,PCMNativeCert.tau,List.replicate_add]

theorem metadata_exact (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert):
    metadata (suppliedClock r F c)=true ↔
      PCMNativeCert.unary c.time=true ∧ PCMNativeCert.unary c.degree=true ∧
      PCMNativeCert.deg c=r.degree ∧ 0<r.degree ∧
      0<PCMNativeCert.tau c ∧ c.clock.length=r.degree+1 := by
  obtain ⟨hc,ht,hd,hclock,he,hb,hcap⟩:=supplied_fields r F c
  unfold metadata
  rw [hc,ht]
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,PCMCertFront1057.shape_exact]
  rw [eqW_exact,hd,he]
  constructor
  · rintro ⟨⟨⟨hu,hv,hpos,hlen⟩,hnt⟩,heq⟩
    have hd:PCMNativeCert.deg c=r.degree:=by simpa [PCMNativeCert.deg] using congrArg List.length heq
    exact ⟨hu,hv,hd,by omega,by simpa [PCMNativeCert.tau,List.ne_nil_iff_length_pos] using hnt,by omega⟩
  · rintro ⟨hu,hv,hd,hpos,ht,hlen⟩
    refine ⟨⟨⟨hu,hv,by omega,by omega⟩,?_⟩,?_⟩
    · simpa [PCMNativeCert.tau,List.ne_nil_iff_length_pos] using ht
    · have hh:=PCMCertFront1057.unaryOK_exact c.degree
      rw [hv] at hh
      have heq:c.degree=List.replicate c.degree.length true:=beq_iff_eq.mp (by simpa [PCMCertFront1057.unaryOK] using hh)
      simpa [←hd,PCMNativeCert.deg] using heq

theorem indexed_input_exact (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert) (i:Nat):
    indexed (pairRaw (suppliedClock r F c) (List.replicate i true)) =
      adjacent (supplied (PCMClocked.base F) (PCMNativeCert.tau c+1) c.clock i) := by
  obtain ⟨hc,ht,hd,hcl,he,hb,hcap⟩:=supplied_fields r F c
  simp [indexed,adjacentInput,packFields,left_pair,right_pair,hb,hcap,hcl,supplied]

theorem endpoint_input_exact (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert)
    (hdeg:c.degree=List.replicate r.degree true):
    endpointInput (suppliedClock r F c)=
      supplied (PCMClocked.base F) (PCMNativeCert.tau c+1) c.clock r.degree := by
  obtain ⟨hc,ht,hd,hcl,he,hb,hcap⟩:=supplied_fields r F c
  simp [endpointInput,packFields,hb,hcap,hcl,hd,hdeg,supplied]

/-- Exact original bounded-clock condition decomposed into a native
front end and runtime-indexed local native predicates. The universal
bounded aggregation over i is the one remaining separate loop bridge. -/
theorem exactClock_indexed (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert):
    PCMClocked.exactClock F r.degree c=true ↔
      front (suppliedClock r F c)=true ∧
      ∀ i<r.degree,indexed (pairRaw (suppliedClock r F c) (List.replicate i true))=true := by
  have hb:0<PCMClocked.base F:=by simp [PCMClocked.base]
  have hd:0<r.degree:=by simp [PCMEnum.Routine.degree]
  rw [front,Bool.and_eq_true,metadata_exact]
  simp only [PCMClocked.exactClock,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hu,hv⟩,he⟩,hd'⟩,ht⟩,hr⟩,hlast⟩
    have hlen:c.clock.length=r.degree+1:=by simp [hr,ClockRecord.rectangle]
    have hraw:PCMCertFront1057.unaryOK c.degree=true:=by rw [PCMCertFront1057.unaryOK_exact,hv]
    have hdeg:c.degree=List.replicate r.degree true:=by
      have h:=beq_iff_eq.mp hraw
      simpa [PCMNativeCert.deg] using h.trans (congrArg (fun n=>List.replicate n true) he)
    obtain ⟨hep,hi⟩:=(exact_indexed _ _ _ _ hb hd hlen).mp ⟨hr,hlast⟩
    refine ⟨⟨⟨hu,hv,he,hd',ht,hlen⟩,?_⟩,?_⟩
    · rw [endpoint_input_exact r F c hdeg];exact hep
    · intro i h; rw [indexed_input_exact];exact hi i h
  · rintro ⟨⟨⟨hu,hv,he,hd',ht,hlen⟩,hep⟩,hi⟩
    have hraw:PCMCertFront1057.unaryOK c.degree=true:=by rw [PCMCertFront1057.unaryOK_exact,hv]
    have hdeg:c.degree=List.replicate r.degree true:=by
      have h:=beq_iff_eq.mp hraw
      simpa [PCMNativeCert.deg] using h.trans (congrArg (fun n=>List.replicate n true) he)
    rw [endpoint_input_exact r F c hdeg] at hep
    obtain ⟨hr,hlast⟩:=(exact_indexed _ _ _ _ hb hd hlen).mpr ⟨hep,fun i h=>by simpa [indexed_input_exact] using hi i h⟩
    exact ⟨⟨⟨⟨⟨⟨hu,hv⟩,he⟩,hd'⟩,ht⟩,hr⟩,hlast⟩

#print axioms metadata_rep
#print axioms front_rep
#print axioms indexed_rep
#print axioms supplied_fields
#print axioms metadata_exact
#print axioms indexed_input_exact
#print axioms endpoint_input_exact
#print axioms exactClock_indexed
end ATG.PaperII.PCMFullClockFront
