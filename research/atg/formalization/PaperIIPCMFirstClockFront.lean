import PaperIIPCMFullClockFront
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMFirstClockFront
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack PCMRecordCompose
open PCMClockIndexed (adjacent adjacent_rep endpoints endpoints_rep supplied indexed_clock_exact)
open PCMFullClockFront (certWord timeWord degreeWord clockWord baseWord suppliedClock supplied_fields
    certWord_rep timeWord_rep degreeWord_rep clockWord_rep baseWord_rep)

/-- First-terminal certificates require only the true supplied clock
upper bound tau≤base^degree, not exact equality at full timeout.
The saturated cap is tau, not tau+1. Numeric firstAccept is separate
and deliberately has no clock rectangle predicate. -/
def metadata (w:Word):Bool :=
  PCMCertFront1057.shape (certWord w) && !(timeWord w==[])

theorem metadata_rep : BRep metadata :=
  PCMConjunctionFull.conjunction _ _
    (PCMBooleanComp.boolComp _ _ PCMCertFront1057.shape_rep certWord_rep)
    (PCMBooleanClosure.complement _ (PCMBooleanComp.boolComp _ _ (eqConst_rep []) timeWord_rep))

def endpointInput : Word→Word :=packFields [baseWord,timeWord,clockWord,degreeWord]
theorem endpointInput_rep : WRep endpointInput :=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact baseWord_rep
  · exact timeWord_rep
  · exact clockWord_rep
  · exact degreeWord_rep

def front (w : Word) : Bool :=metadata w && endpoints (endpointInput w)
theorem front_rep : BRep front :=
  PCMConjunctionFull.conjunction _ _ metadata_rep
    (PCMBooleanComp.boolComp endpoints endpointInput endpoints_rep endpointInput_rep)

def adjacentInput : Word→Word :=packFields
  [fun w=>baseWord (left w),fun w=>timeWord (left w),fun w=>clockWord (left w),right]
theorem adjacentInput_rep : WRep adjacentInput :=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact PCMWordCompFull.wordComp baseWord left baseWord_rep PCMLeft.left_rep
  · exact PCMWordCompFull.wordComp timeWord left timeWord_rep PCMLeft.left_rep
  · exact PCMWordCompFull.wordComp clockWord left clockWord_rep PCMLeft.left_rep
  · exact PCMRight.right_rep

def indexed (w : Word) : Bool :=adjacent (adjacentInput w)
theorem indexed_rep : BRep indexed :=
  PCMBooleanComp.boolComp adjacent adjacentInput adjacent_rep adjacentInput_rep

theorem unary_value (w:Word) (h:PCMNativeCert.unary w=true) :
    w=List.replicate w.length true :=by
  have he:=PCMCertFront1057.unaryOK_exact w
  rw [h] at he
  exact beq_iff_eq.mp he

theorem metadata_exact (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert) :
    metadata (suppliedClock r F c)=true ↔
      PCMNativeCert.unary c.time=true ∧ PCMNativeCert.unary c.degree=true ∧
      0<PCMNativeCert.deg c ∧ 0<PCMNativeCert.tau c ∧ c.clock.length=PCMNativeCert.deg c+1 :=by
  obtain ⟨hc,ht,hd,hclock,he,hb,hcap⟩:=supplied_fields r F c
  unfold metadata
  rw [hc,ht]
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,PCMCertFront1057.shape_exact]
  constructor
  · rintro ⟨⟨hu,hv,hd,hlen⟩,hnt⟩
    exact ⟨hu,hv,hd,by simpa [PCMNativeCert.tau,List.ne_nil_iff_length_pos] using hnt,hlen⟩
  · rintro ⟨hu,hv,hd,ht,hlen⟩
    exact ⟨⟨hu,hv,hd,hlen⟩,by simpa [PCMNativeCert.tau,List.ne_nil_iff_length_pos] using ht⟩

theorem indexed_input_exact (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert) (i:Nat)
    (ht:PCMNativeCert.unary c.time=true):
    indexed (pairRaw (suppliedClock r F c) (List.replicate i true))=
      adjacent (supplied (PCMClocked.base F) (PCMNativeCert.tau c) c.clock i) :=by
  obtain ⟨hc,hT,hd,hcl,he,hb,hcap⟩:=supplied_fields r F c
  have hTime:c.time=List.replicate (PCMNativeCert.tau c) true:=unary_value _ ht
  simp only [indexed,adjacentInput,packFields,List.map_cons,List.map_nil,left_pair,right_pair,hb,hT,hcl,supplied]
  rw [hTime]

theorem endpoint_input_exact (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert)
    (ht:PCMNativeCert.unary c.time=true) (hd:PCMNativeCert.unary c.degree=true):
    endpointInput (suppliedClock r F c)=
      supplied (PCMClocked.base F) (PCMNativeCert.tau c) c.clock (PCMNativeCert.deg c) :=by
  obtain ⟨hc,hT,hD,hcl,he,hb,hcap⟩:=supplied_fields r F c
  have hTime:c.time=List.replicate (PCMNativeCert.tau c) true:=unary_value _ ht
  have hDeg:c.degree=List.replicate (PCMNativeCert.deg c) true:=unary_value _ hd
  simp only [endpointInput,packFields,List.map_cons,List.map_nil,hb,hT,hD,hcl,supplied]
  rw [hTime,hDeg]

theorem firstClock_indexed (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert):
    (PCMNativeCert.unary c.time=true ∧ PCMNativeCert.unary c.degree=true ∧
      ClockRecord.check (PCMClocked.base F) (PCMNativeCert.tau c) (PCMNativeCert.deg c) c.clock=true) ↔
      front (suppliedClock r F c)=true ∧
      ∀ i<PCMNativeCert.deg c,indexed (pairRaw (suppliedClock r F c) (List.replicate i true))=true :=by
  have hb:0<PCMClocked.base F:=by simp [PCMClocked.base]
  rw [front,Bool.and_eq_true,metadata_exact]
  constructor
  · rintro ⟨hu,hv,hclock⟩
    obtain ⟨_,ht,hd,hr,hpow⟩:=(ClockRecord.clock_check_iff _ _ _ _).mp hclock
    have hlen:c.clock.length=PCMNativeCert.deg c+1:=by simp [hr,ClockRecord.rectangle]
    obtain ⟨hep,hi⟩:=(indexed_clock_exact _ _ _ _ hb ht hd hlen).mp hclock
    refine ⟨⟨⟨hu,hv,hd,ht,hlen⟩,?_⟩,?_⟩
    · rw [endpoint_input_exact r F c hu hv];exact hep
    · intro i h;rw [indexed_input_exact r F c i hu];exact hi i h
  · rintro ⟨⟨⟨hu,hv,hd,ht,hlen⟩,hep⟩,hi⟩
    rw [endpoint_input_exact r F c hu hv] at hep
    have hclock:ClockRecord.check (PCMClocked.base F) (PCMNativeCert.tau c) (PCMNativeCert.deg c) c.clock=true:=
      (indexed_clock_exact _ _ _ _ hb ht hd hlen).mpr ⟨hep,fun i h=>by simpa [indexed_input_exact r F c i hu] using hi i h⟩
    exact ⟨hu,hv,hclock⟩

#print axioms metadata_rep
#print axioms front_rep
#print axioms indexed_rep
#print axioms firstClock_indexed
end ATG.PaperII.PCMFirstClockFront
