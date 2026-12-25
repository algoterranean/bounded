import PaperIIPCMPayload
import PaperIIPCMModel

/-! Concrete actual learner and executable R in the Mathlib ultrafilter
PCM theorem. The only remaining interfaces are ordinary FP
representability/closure and native universality (including tailoring),
not certificate soundness or completeness. -/
namespace ATG.PaperII.PCMClosure
open Set Filter
open PCMEnum PCMClocked PCMClockedChecker PCMNumericTrace PCMLiteralLearner
open PCMFinite PCMFiniteModel PCMPayload

def FP (f : Nat → Word) : Prop := ∃ j, ∀ m, H j m = f m
def PS (N : Nat → Prop) : Prop :=
  ∃ r : Routine, ∀ m, decisionValue r (PCMBatch.unaryInput m) = true ↔ N m

noncomputable def codeBound (E : Word) (j : Nat) : Option Nat := by
  classical
  exact if h : ∃ B c raw w, firstAccept E (PCMBatch.unaryInput j) c = some w ∧
    PaperI.Native.unmark w = some raw ∧ B = wordCode raw
  then some (Classical.choose h) else none

theorem bound_code_eq (r j : Nat) : bound r j = codeBound (numericCode r) j := by
  classical
  unfold bound codeBound
  split
  · rename_i h
    split
    · rename_i h'
      apply congrArg some
      obtain ⟨c,hc⟩ := Classical.choose_spec h
      obtain ⟨c',raw,w,hw,hr,hB⟩ := Classical.choose_spec h'
      have hc' : numericCert r j c' = some (Classical.choose h') := by
        simp [numericCert,hw,hr,hB,Bind.bind,Option.bind]
      exact numericCert_unique hc hc'
    · rename_i hn
      obtain ⟨c,hc⟩ := Classical.choose_spec h
      unfold numericCert at hc
      cases hw : firstAccept (numericCode r) (PCMBatch.unaryInput j) c with
      | none => simp [hw] at hc
      | some w =>
        cases hr : PaperI.Native.unmark w with
        | none => simp [hw,hr] at hc
        | some raw => exact False.elim (hn ⟨wordCode raw,c,raw,w,hw,hr,rfl⟩)
  · rename_i hn
    split
    · rename_i h
      obtain ⟨c,raw,w,hw,hr,hB⟩ := Classical.choose_spec h
      have hc : numericCert r j c = some (Classical.choose h) := by
        simp [numericCert,hw,hr,hB,Bind.bind,Option.bind]
      exact False.elim (hn ⟨_,c,hc⟩)
    · rfl

def PC (b : Nat → Option Nat) : Prop := ∃ E, ∀ j, codeBound E j = b j

theorem H_FP (i : Nat) : FP (H i) := ⟨i,fun _ => rfl⟩

/-- A fixed actual Q can check raw equality to the i-th clocked
generator and ignore its base certificate. The needed representability
is an explicit ordinary native program construction premise. -/
theorem concrete_tailoring
    (qClosure : ∀ i (s : Routine), ∃ q : Routine, ∀ m F c,
      decisionValue q (PCMChecker.queryInput m F c) = true ↔
        decisionValue s (PCMBatch.unaryInput m) = true ∧ F = H i m) :
    Tailoring (conflict:=C) (bound:=bound) S V H H Q PS PC := by
  intro i N b hN hb hmod
  obtain ⟨s,hs⟩ := hN
  obtain ⟨E,hE⟩ := hb
  obtain ⟨q,hq⟩ := qClosure i s
  let r := wordCode (ConePack.encode [encodeRoutine s,encodeRoutine q,E])
  have hr : specAt r = (s,q,E) := specAt_surjective s q E
  have hS : ∀ m, S r m = true ↔ N m := by
    intro m
    simpa [S,hr] using hs m
  have hB : ∀ j, bound r j = b j := by
    intro j
    rw [bound_code_eq,numericCode,hr]
    exact hE j
  have hQ : ∀ m F c,Q r m F c = true ↔ N m ∧ F=H i m := by
    intro m F c
    simp [Q,hr,hq,hs]
  refine ⟨r,hS,hB,?_,?_⟩
  · intro j m
    constructor
    · rintro ⟨hm,F,c,hq',hv⟩
      have he := (hQ m F c).mp hq'
      rw [he.2] at hv
      exact ⟨(hS m).mp hm,hv⟩
    · rintro ⟨hm,hv⟩
      exact ⟨(hS m).mpr hm,H i m,H 0 m,(hQ m _ _).mpr ⟨hm,rfl⟩,hv⟩
  · exact fun m hm => (hQ m _ _).mpr ⟨hm,rfl⟩

theorem concrete_certifies
    (producerFP : ∀ r i, FP (fun m => makeCert r m (H i m) (H 0 m))) :
    CertificateCompleteness actualEvents S V H H Q PCMExecutable.R := by
  intro r i
  obtain ⟨l,hl⟩ := producerFP r i
  refine ⟨l,fun m hp hq hf => ?_⟩
  rw [hl]
  exact makeCert_correct _ _ _ _ (by simpa [PCMExecutable.permit_exact] using hp) hq hf

theorem concrete_pcm_lcc
    (pcm : PCM V FP PS H PC)
    (qClosure : ∀ i (s : Routine), ∃ q : Routine, ∀ m F c,
      decisionValue q (PCMChecker.queryInput m F c) = true ↔
        decisionValue s (PCMBatch.unaryInput m) = true ∧ F = H i m)
    (producerFP : ∀ r i, FP (fun m => makeCert r m (H i m) (H 0 m)))
    (positiveP : ∀ N i j, PS N → PS (fun m => N m ∧ V (H i m) (H j m) = true))
    (permitP : ∀ r, PS (fun m => PCMExecutable.permit S r m = true))
    (tailP : ∀ N n, PS N → PS (fun m => N m ∧ n<m))
    (initP : PS (fun _ => True)) :
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R := by
  apply pcm_lcc_actual_ultrafilter actualEvents S V H H Q PCMExecutable.R FP PS PC
    pcm H_FP (concrete_tailoring qClosure) (concrete_certifies producerFP)
    positiveP _ tailP initP (fun _ _ _ => Iff.rfl) PCMExecutable.R_sound
  intro r
  simpa [PCMExecutable.permit_exact] using permitP r

#print axioms bound_code_eq
#print axioms concrete_tailoring
#print axioms concrete_certifies
#print axioms concrete_pcm_lcc
end ATG.PaperII.PCMClosure
