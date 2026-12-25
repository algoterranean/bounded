import PaperIIPCMLogOnePrefix
import PaperIIPCMPermitLocalGate

/-! Single-prefix finite permit stages: only bounded conflict counts,
actual numeric-event presence, and first unresolved row. The mathematical
normal form preserves the exact original proof-erased permitKernel. -/
namespace ATG.PaperII.PCMPermitNormalForm
open PaperI.Native PCMKernelClosure PCMEnum PCMLiteralLearner PCMExecutable PCMFiniteLog PCMLogOnePrefix
open PCMPermitLocalGate

def conflictCount (r j s:Nat):Nat :=
  ((List.range (s+1)).filter fun m=>discover r j m s).length

theorem conflict_count_exact (r j s:Nat):
    (observed r j s).length=conflictCount r j s := by rw [observe_exact];rfl

theorem invalid_exact (r s:Nat): invalidAt r s=true ↔
    ∃ j≤s,∃ B,Event.numeric r j B∈logAt s ∧ B<conflictCount r j s := by
  unfold invalidAt
  simp only [List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨j,hj,h⟩
    rw [known_exact] at h
    cases he:answer r j s with
    | none=>simp [he] at h
    | some B=>
      have hB:(B<(observed r j s).length):=by simpa [he] using h
      exact ⟨j,by omega,B,(answered_mem _ _ _ _).mp he,by simpa [conflict_count_exact] using hB⟩
  · rintro ⟨j,hj,B,hmem,hB⟩
    have he := (answered_mem _ _ _ _).mpr hmem
    exact ⟨j,by omega,by simp [known_exact,he,conflict_count_exact,hB]⟩

theorem flagged_exact (r s:Nat): flagged r s=true ↔
    ∃ t≤s,∃ j≤t,∃ B,Event.numeric r j B∈logAt t ∧ B<conflictCount r j t := by
  unfold flagged
  simp only [List.any_eq_true,List.mem_range,invalid_exact]
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨t,by omega,h⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨t,by omega,h⟩

theorem answer_none_iff (r j s:Nat) :
    answer r j s=none ↔ ¬∃ B,Event.numeric r j B∈logAt s := by
  constructor
  · intro h
    rintro ⟨B,hB⟩
    rw [(answered_mem _ _ _ _).mpr hB] at h
    contradiction
  · intro h
    cases he:answer r j s with
    | none=>rfl
    | some B=>exfalso;exact h ⟨B,(answered_mem _ _ _ _).mp he⟩

theorem unresolved_exact (r j s:Nat): unresolved r j s=true ↔
    0<conflictCount r j s ∧ ¬∃ B,Event.numeric r j B∈logAt s := by
  simp [unresolved,known_exact,answer_none_iff,←conflict_count_exact,List.length_pos_iff_ne_nil]

def mask (u:Nat→Bool) (s:Nat):Word := (List.range s).map u

theorem mask_length (u:Nat→Bool)(s:Nat): (mask u s).length=s:=by simp [mask]
theorem mask_get (u:Nat→Bool)(s i:Nat)(hi:i<(mask u s).length):
    (mask u s)[i]=u i:=by simp [mask]

theorem progress_idx (u:Nat→Bool) (s:Nat):
    progressFast u s=(mask u s).findIdx id := by
  rw [progressFast_exact]
  let w:=mask u s
  let k:=w.findIdx id
  have hk:k≤s:=by have h:=@List.findIdx_le_length Bool id w;simpa [w,k,mask] using h
  change PCMFinite.progressAux u s=k
  apply Nat.le_antisymm
  · by_cases h:k<s
    · have hi:k<w.length:=by simpa [w,mask] using h
      have ht:=@List.findIdx_getElem Bool id w hi
      have he: u k=true:=by simpa [k,w,mask_get] using ht
      exact PCMFinite.progress_upper _ _ _ h he
    · exact (PCMFinite.progress_le _ _).trans (by omega)
  · apply PCMFinite.progress_lower _ _ _ hk
    intro i hi
    have h:=@List.not_of_lt_findIdx Bool id w i hi
    simpa [w,mask_get] using h

def progressWord (w:Word):Word := List.replicate (w.findIdx id) true
theorem progressWord_rep :WRep progressWord := PCMRecordHot.hotIndex_rep

theorem progress_word_exact (r s:Nat):
    progressWord (mask (fun j=>unresolved r j s) s)=List.replicate (progress r s) true := by
  simp [progress,progressWord,progress_idx]

theorem permit_normal (S':Nat→Nat→Bool) (r m:Nat) :
    permit S' r m=true ↔
    r≤m ∧ flagged r m=false ∧ S' r m=true ∧
    ∀ t<m,priorGate (priorInput (S' r t) (progress r t) (progress r m))=true := by
  simp only [permit,Bool.and_eq_true,enum_exact,Bool.not_eq_true',List.all_eq_true,List.mem_range,
    priorGate_exact,Bool.or_eq_true,decide_eq_true_eq]
  simp only [decide_eq_false_iff_not,Bool.not_eq_true]
  tauto

#print axioms conflict_count_exact
#print axioms invalid_exact
#print axioms flagged_exact
#print axioms answer_none_iff
#print axioms unresolved_exact
#print axioms mask_length
#print axioms mask_get
#print axioms progress_idx
#print axioms progressWord_rep
#print axioms progress_word_exact
#print axioms permit_normal
end ATG.PaperII.PCMPermitNormalForm
