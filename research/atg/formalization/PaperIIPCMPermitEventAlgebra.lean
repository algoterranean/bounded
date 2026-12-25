import PaperIIPCMPermitTableAlgebra

/-! Isolate the remaining event-prefix native source. Conditional only on
the parameter-preserving table compiler and literal discovery/answer
outputs, derive the actual fixed-r finite counts and unresolved rows.
Answer bounds stay in their original raw ordinal representation. -/
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMPermitEventAlgebra
open PaperI.Native PCMKernelClosure PCMRecordFields ConePack PCMRecordLocal
open PCMClockIndexed PCMRecordHeadStep PCMRecordLengthOrder
open PCMExecutable PCMEnum PCMPermitNormalForm PCMPermitTableAlgebra PCMPermitLocalGate

def discoverW (r:Nat) (w:Word):Bool :=
  discover r (nth 0 (right w)).length (left w).length (nth 1 (right w)).length

def answerW (r:Nat) (w:Word):Word :=
  match answer r (nth 0 w).length (nth 1 w).length with
  | none=>encode [[false],[]]
  | some B=>encode [[true],wordAt B]

structure EventSource (r:Nat):Prop where
  conflict : BRep (discoverW r)
  numeric : WRep (answerW r)

def row (j s:Nat):Word := encode [List.replicate j true,List.replicate s true]

theorem row_fields (j s:Nat): nth 0 (row j s)=List.replicate j true ∧
    nth 1 (row j s)=List.replicate s true := by
  exact ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩

theorem discover_row (r j m s:Nat):
    discoverW r (pairRaw (List.replicate m true) (row j s))=discover r j m s := by
  obtain ⟨h0,h1⟩:=row_fields j s
  simp [discoverW,left_pair,right_pair,h0,h1]

theorem answer_row (r j s:Nat): answerW r (row j s)=
    match answer r j s with
    | none=>encode [[false],[]]
    | some B=>encode [[true],wordAt B] := by
  obtain ⟨h0,h1⟩:=row_fields j s
  simp [answerW,h0,h1]

def countW (r:Nat):Word→Word := countOf (discoverW r) (nth 1) id

theorem countW_rep (K:PTable)(r:Nat)(E:EventSource r):WRep (countW r) :=
  countOf_rep K _ _ _ E.conflict (nth_rep 1) PCMIdentity.identity_rep

theorem countW_exact (r j s:Nat):
    countW r (row j s)=List.replicate (conflictCount r j s) true := by
  unfold countW
  rw [countOf_exact]
  obtain ⟨h0,h1⟩:=row_fields j s
  simp [h1,conflictCount,discover_row]

def answerFlag (r:Nat) (w:Word):Bool:=eqConst [true] (nth 0 (answerW r w))
def rawBound (r:Nat) (w:Word):Word:=nth 1 (answerW r w)

theorem answerFlag_rep (r:Nat)(E:EventSource r):BRep (answerFlag r) := by
  unfold answerFlag
  exact PCMBooleanComp.boolComp (eqConst [true]) _ (eqConst_rep [true])
    (PCMWordCompFull.wordComp (nth 0) _ (nth_rep 0) E.numeric)

theorem rawBound_rep (r:Nat)(E:EventSource r):WRep (rawBound r) := by
  unfold rawBound
  exact PCMWordCompFull.wordComp (nth 1) _ (nth_rep 1) E.numeric

theorem answerFlag_exact (r j s:Nat):
    answerFlag r (row j s)=(answer r j s).isSome :=by
  unfold answerFlag
  rw [answer_row]
  cases h:answer r j s with
  | none=>rw [show nth 0 (encode [[false],[]])=[false] from nth_encode _ _ (by simp)];rfl
  | some B=>rw [show nth 0 (encode [[true],wordAt B])=[true] from nth_encode _ _ (by simp)];rfl

theorem rawBound_exact (r j s B:Nat)(h:answer r j s=some B):
    rawBound r (row j s)=wordAt B :=by
  unfold rawBound
  rw [answer_row,h]
  exact nth_encode _ _ (by simp)

def hitCtx (r:Nat) (w:Word):Word:=fields [countW r,rawBound r] w
theorem hitCtx_rep (K:PTable)(r:Nat)(E:EventSource r):WRep (hitCtx r) :=by
  apply fields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact countW_rep K _ E
  · exact rawBound_rep _ E

def hitRepack (w:Word):Word:=fields [left,fun w=>nth 0 (right w),fun w=>nth 1 (right w)] w
theorem hitRepack_rep:WRep hitRepack:=by
  apply fields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact PCMLeft.left_rep
  · exact PCMWordCompFull.wordComp (nth 0) right (nth_rep 0) PCMRight.right_rep
  · exact PCMWordCompFull.wordComp (nth 1) right (nth_rep 1) PCMRight.right_rep

def hitLocal (w:Word):Bool:=hitGate (hitRepack w)
theorem hitLocal_rep:BRep hitLocal :=PCMBooleanComp.boolComp hitGate hitRepack hitGate_rep hitRepack_rep

def invalidRow (r:Nat)(w:Word):Bool:=
  answerFlag r w && anyOf hitLocal (countW r) (hitCtx r) w

theorem invalidRow_rep (K:PTable)(r:Nat)(E:EventSource r):BRep (invalidRow r) :=
  PCMConjunctionFull.conjunction (answerFlag r) (anyOf hitLocal (countW r) (hitCtx r)) (answerFlag_rep _ E)
    (anyOf_rep K _ _ _ hitLocal_rep (countW_rep K _ E) (hitCtx_rep K _ E))

theorem hitInput_exact (r j s i B:Nat)(h:answer r j s=some B):
    hitRepack (pairRaw (List.replicate i true) (hitCtx r (row j s)))=
      hitInput i (conflictCount r j s) (wordAt B) :=by
  have h0:hitCtx r (row j s)=encode [List.replicate (conflictCount r j s) true,wordAt B]:=by
    simp [hitCtx,PCMClockIndexed.fields,countW_exact,rawBound_exact _ _ _ _ h]
  have h1:nth 0 (encode [List.replicate (conflictCount r j s) true,wordAt B])=
      List.replicate (conflictCount r j s) true:=nth_encode _ _ (by simp)
  have h2:nth 1 (encode [List.replicate (conflictCount r j s) true,wordAt B])=
      wordAt B:=nth_encode _ _ (by simp)
  simp [hitRepack,PCMClockIndexed.fields,left_pair,right_pair,h0,h1,h2,hitInput]

theorem invalidRow_exact (r j s:Nat): invalidRow r (row j s)=true ↔
    ∃ B,answer r j s=some B ∧ B<conflictCount r j s :=by
  unfold invalidRow
  rw [answerFlag_exact]
  cases h:answer r j s with
  | none=>simp
  | some B=>
    simp only [Option.isSome_some,Bool.true_and,anyOf_exact,countW_exact,List.length_replicate,
      Option.some.injEq]
    constructor
    · rintro ⟨i,hi,hg⟩
      have hh:(hitGate (hitInput i (conflictCount r j s) (wordAt B)))=true:=by
        simpa only [hitLocal,hitInput_exact _ _ _ _ _ h] using hg
      obtain ⟨h1,h2⟩:=(hitGate_exact _ _ _).mp hh
      rw [wordAt_inverse] at h2
      exact ⟨B,rfl,by omega⟩
    · rintro ⟨B',he,hb⟩
      subst B'
      refine ⟨B,by omega,?_⟩
      rw [hitLocal,hitInput_exact _ _ _ _ _ h]
      exact (hitGate_exact _ _ _).mpr ⟨hb,wordAt_inverse _⟩

def unresolvedRow (r:Nat)(w:Word):Bool:=
  !eqConst [] (countW r w) && !answerFlag r w

theorem unresolvedRow_rep (K:PTable)(r:Nat)(E:EventSource r):BRep (unresolvedRow r) :=
  PCMConjunctionFull.conjunction _ _
    (PCMBooleanClosure.complement _ (PCMBooleanComp.boolComp (eqConst []) _ (eqConst_rep []) (countW_rep K _ E)))
    (PCMBooleanClosure.complement _ (answerFlag_rep _ E))

theorem unresolvedRow_exact (r j s:Nat):
    unresolvedRow r (row j s)=unresolved r j s := by
  apply Bool.eq_iff_iff.mpr
  rw [unresolved_exact,unresolvedRow,answerFlag_exact,countW_exact]
  simp [eqConst,answer_none_iff]

#print axioms row_fields
#print axioms discover_row
#print axioms answer_row
#print axioms countW_rep
#print axioms countW_exact
#print axioms answerFlag_rep
#print axioms rawBound_rep
#print axioms answerFlag_exact
#print axioms rawBound_exact
#print axioms hitCtx_rep
#print axioms hitRepack_rep
#print axioms hitLocal_rep
#print axioms invalidRow_rep
#print axioms hitInput_exact
#print axioms invalidRow_exact
#print axioms unresolvedRow_rep
#print axioms unresolvedRow_exact
end ATG.PaperII.PCMPermitEventAlgebra
