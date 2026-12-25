import PaperIIPCMSourceCoverage
import PaperIIPCMNativeComplete

/-! Transfer the actual numerical LCC to the computably covered
SourceModel family on unary physical input words. We do NOT assume that
a malformed original H output is a valid marked word. Compatibility
uses canonical re-marked source representatives; coverage only strips
a genuine marker after actual positive acceptance or successful
negative certificate decoding. -/
namespace ATG.PaperII.PCMLCCSourceBridge
open PaperI.Native PCMKernelClosure PCMEnum PCMClockedChecker PCMFiniteModel PCMFinite
open PCMSourceNormalization PCMSourceCoverage SourceModel DynamicLCC
open SourceMarkerClosure PCMClosure Set Filter
set_option maxHeartbeats 1000000

def physical (m:Nat):PaperI.Native.Bits:=List.replicate m true

/-- Actual push-forward large sets, supported on literal unary inputs. -/
def sourceLarge (U:Ultrafilter Nat):Large PaperI.Native.Bits where
  mem p:=(asLarge U).mem (fun m=>p (physical m))
  whole:=(asLarge U).whole
  proper:=(asLarge U).proper
  mono h hp:=(asLarge U).mono (fun m hm=>h (physical m) hm) hp
  inter h₁ h₂:=(asLarge U).inter h₁ h₂
  split h:=(asLarge U).split h

theorem sourceLarge_unbounded (U:Ultrafilter Nat)
    (hn:∀ n,{m:Nat|n<m}∈(U:Filter Nat)):
    ∀ K,(sourceLarge U).mem (fun x=>K≤x.length):=by
  intro K
  apply (asLarge U).mono _ (hn K)
  intro m hm
  simpa only [physical,List.length_replicate] using (Nat.le_of_lt hm)

def sourceNeg (x F c:PaperI.Native.Bits):Bool:=PCMExecutable.R x.length (mark F) (mark c)

theorem mark_dropLast (w:Word)(h:∃ b:Word,w=mark b):mark w.dropLast=w:=by
  obtain ⟨b,rfl⟩:=h
  simp [mark]

theorem positive_marked {F a:Word}(h:RawParser.verify F a=true):
    ∃ b:Word,a=mark b :=
  (PCMVerifyPreparedReduction.validMark_iff a).mp
    (PCMVerifyPreparedReduction.verify_true_marked h).2

theorem encoded_marked (ls:List Word):∃ b:Word,ConePack.encode ls=mark b:=by
  cases ls with
  | nil=>exact ⟨[],rfl⟩
  | cons a ls=>exact ⟨pairRaw a (ConePack.encode ls),(mark_pairRaw _ _).symm⟩

theorem negative_marked {m:Nat}{F w:Word}(h:PCMExecutable.R m F w=true):
    ∃ b:Word,w=mark b:=by
  unfold PCMExecutable.R at h
  cases hd:PCMCheckerWord.decodePayload w with
  | none=>simp [hd] at h
  | some p=>
    unfold PCMCheckerWord.decodePayload at hd
    cases he:ConePack.decode w with
    | none=>simp [he,Bind.bind,Option.bind] at hd
    | some ls=>
      rw [←ConePack.decode_sound _ _ he]
      exact encoded_marked ls

theorem canonical_H (j m:Nat):
    H (clockedIndex (PCMSourceNormalization.sourceAt j)) m=
      mark (value (PCMSourceNormalization.sourceAt j) (physical m)):=
  clockedIndex_H _ _

theorem source_lcc_transfer (U:Ultrafilter Nat)
    (h:LCC (asLarge U) H H V PCMExecutable.R):
    LCC (sourceLarge U) (fun j x=>value (PCMSourceNormalization.sourceAt j) x)
      (fun j x=>value (PCMSourceNormalization.sourceAt j) x) rawV sourceNeg :=by
  constructor
  · intro i j l
    have hc:=h.1 (clockedIndex (PCMSourceNormalization.sourceAt i))
      (clockedIndex (PCMSourceNormalization.sourceAt j))
      (clockedIndex (PCMSourceNormalization.sourceAt l))
    apply (asLarge U).mono _ hc
    intro m hm
    change ¬(RawParser.verify
      (mark (value (PCMSourceNormalization.sourceAt i) (physical m)))
      (mark (value (PCMSourceNormalization.sourceAt j) (physical m)))=true ∧
      PCMExecutable.R (physical m).length
        (mark (value (PCMSourceNormalization.sourceAt i) (physical m)))
        (mark (value (PCMSourceNormalization.sourceAt l) (physical m)))=true)
    simpa only [canonical_H,physical,List.length_replicate] using hm
  · intro i
    obtain ⟨a,b,hcov⟩:=h.2 (clockedIndex (PCMSourceNormalization.sourceAt i))
    refine ⟨a,b,?_⟩
    apply (asLarge U).mono _ hcov
    intro m hm
    change V (H (clockedIndex (PCMSourceNormalization.sourceAt i)) m) (H a m)=true ∨ PCMExecutable.R m (H (clockedIndex (PCMSourceNormalization.sourceAt i)) m) (H b m)=true at hm
    rw [canonical_H] at hm
    have ha:value (PCMSourceNormalization.sourceAt a) (physical m)=(H a m).dropLast:=sourceAt_unary _ _
    have hb:value (PCMSourceNormalization.sourceAt b) (physical m)=(H b m).dropLast:=sourceAt_unary _ _
    change RawParser.verify (mark (value (PCMSourceNormalization.sourceAt i) (physical m)))
      (mark (value (PCMSourceNormalization.sourceAt a) (physical m)))=true ∨
      PCMExecutable.R (physical m).length (mark (value (PCMSourceNormalization.sourceAt i) (physical m)))
        (mark (value (PCMSourceNormalization.sourceAt b) (physical m)))=true
    rcases hm with hp|hn
    · have hm:=mark_dropLast _ (positive_marked hp)
      exact Or.inl (by rw [ha,hm];exact hp)
    · have hm:=mark_dropLast _ (negative_marked hn)
      exact Or.inr (by rw [hb,hm];simpa only [physical,List.length_replicate] using hn)

theorem source_pcm_lcc (pcm:PCM V FP PS H PC):
    ∃ U:Ultrafilter Nat,
      (∀ K,(sourceLarge U).mem (fun x=>K≤x.length)) ∧
      LCC (sourceLarge U) (fun j x=>value (PCMSourceNormalization.sourceAt j) x)
        (fun j x=>value (PCMSourceNormalization.sourceAt j) x) rawV sourceNeg :=by
  obtain ⟨U,hn,h⟩:=PCMNativeComplete.concrete_pcm_lcc pcm
  exact ⟨U,sourceLarge_unbounded U hn,source_lcc_transfer U h⟩

#print axioms sourceLarge_unbounded
#print axioms mark_dropLast
#print axioms positive_marked
#print axioms negative_marked
#print axioms source_lcc_transfer
#print axioms source_pcm_lcc
end ATG.PaperII.PCMLCCSourceBridge
