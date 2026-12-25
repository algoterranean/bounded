import PaperIIPCMCanonicalLaneExact
import PaperIIPCMFixedLaneSource
import PaperIIPCMIndexedPrefix

/-! The actual strict fixed-r canonical gate suffices for the same
ultrafilter's positive/negative coverage. Pair the ordinary fixed
ordinal with the effective witness routine index. The tagged wrapper
is only for proof-level LCC; actual source representatives and SAT
witnesses remain the old raw words. -/
namespace ATG.PaperII.PCMCanonicalLaneLCC
open PCMCanonicalLane PCMFixedLane PCMFixedLaneModel PCMFixedLaneSource
open PCMIndexedPrefix PCMLCCSourceBridge PCMSourceNormalization PCMSourceCoverage
open PCMEnum PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel SourceModel DynamicLCC
open PaperI.Native Set Filter SourceMarkerClosure
set_option maxHeartbeats 1000000

def laneH (j:Nat):SourceModel.Routine:=sourceAt (Nat.unpair j).2

def canonicalNeg (j:Nat) (x F c:PaperI.Native.Bits):Bool :=
  canonicalGate (Nat.unpair j).1 (laneInput x.length (mark F) (mark c))

theorem laneH_pair (r b:Nat):laneH (Nat.pair r b)=sourceAt b :=by
  simp [laneH,Nat.unpair_pair]

theorem laneH_covers : Covers laneH :=by
  intro P
  obtain ⟨b,hb⟩:=sourceCovers P
  exact ⟨Nat.pair 0 b,by simpa only [laneH_pair] using hb⟩

theorem canonical_neg_sound (j:Nat) (x F c:PaperI.Native.Bits)
    (h:canonicalNeg j x F c=true):sourceNeg x F c=true :=
  source_lane_sound _ _ _ _ (canonical_sound _ _ _ _ h)

theorem canonical_negative_on_region (U:Ultrafilter Nat) (i r b:Nat)
    (h:(asLarge U).mem (fun m=>NegativeFacts r m (clockedIndex (sourceAt i)) b)):
    (sourceLarge U).mem (fun x=>canonicalNeg (Nat.pair r b) x
      (value (sourceAt i) x) (value (laneH (Nat.pair r b)) x)=true):=by
  apply (asLarge U).mono _ h
  intro m hm
  obtain ⟨hEq,hp,hq,hf,hR⟩:=hm
  have hc:=canonical_complete r m (H (clockedIndex (sourceAt i)) m) (H 0 m) hp hq hf
  rw [←hEq] at hc
  rw [canonical_H] at hc hR
  have hm':mark (H b m).dropLast=H b m:=mark_dropLast _ (negative_marked (lane_sound _ _ _ _ hR))
  have hb:value (sourceAt b) (physical m)=(H b m).dropLast:=sourceAt_unary _ _
  change canonicalNeg (Nat.pair r b) (physical m) (value (sourceAt i) (physical m))
    (value (laneH (Nat.pair r b)) (physical m))=true
  rw [laneH_pair]
  change canonicalGate (Nat.unpair (Nat.pair r b)).1
    (laneInput (physical m).length (mark (value (sourceAt i) (physical m)))
      (mark (value (sourceAt b) (physical m))))=true
  rw [Nat.unpair_pair,hb,hm']
  rw [show (physical m).length=m by simp only [physical,List.length_replicate]]
  exact hc

private theorem coverage_of_polarities {I W:Type} (U:Large I)
    (g h:Nat→I→W) (V:W→W→Bool) (R:I→W→W→Bool)
    (hp:∀ i,Positive U g h V i ∨ Negative U g h R i):Coverage U g h V R:=by
  intro i
  rcases hp i with ⟨a,ha⟩|⟨b,hb⟩
  · exact ⟨a,a,U.mono (fun _ hm=>Or.inl hm) ha⟩
  · exact ⟨b,b,U.mono (fun _ hm=>Or.inr hm) hb⟩

/-- Exact actual indexed LCC for the native canonical fixed-r gates.
This does not posit existence of an arbitrary dynamic ordinal compiler. -/
theorem canonical_lane_lcc (pcm:PCM V FP PS H PC):
    ∃ U:Ultrafilter Nat,(∀ K,(sourceLarge U).mem (fun x=>K≤x.length)) ∧
      IndexedLCC (sourceLarge U) (fun i x=>value (sourceAt i) x)
        (fun j x=>value (laneH j) x) canonicalNeg :=by
  obtain ⟨U,hu,hcomp,hcov⟩:=concrete_lane_lcc pcm
  have hc:Coverage (asLarge U) H H V PCMExecutable.R:=by
    intro i
    rcases hcov i with hp|hn
    · obtain ⟨a,ha⟩:=hp
      exact ⟨a,0,(asLarge U).mono (fun _ hm=>Or.inl hm) ha⟩
    · obtain ⟨r,b,hb⟩:=hn
      exact ⟨0,b,(asLarge U).mono (fun _ hm=>Or.inr (lane_sound _ _ _ _ hm.2.2.2.2)) hb⟩
  have hL:=source_lcc_transfer U ⟨hcomp,hc⟩
  refine ⟨U,sourceLarge_unbounded U hu,?_,?_⟩
  · intro i j l
    apply (sourceLarge U).mono _ (hL.1 i (Nat.unpair j).2 (Nat.unpair l).2)
    intro x hx hh
    exact hx ⟨hh.1,canonical_neg_sound _ _ _ _ hh.2⟩
  · apply coverage_of_polarities
    intro i
    rcases hcov (clockedIndex (sourceAt i)) with hp|hn
    · obtain ⟨a,ha⟩:=hp
      refine Or.inl ⟨Nat.pair 0 a,?_⟩
      apply (asLarge U).mono _ ha
      intro m hm
      rw [canonical_H] at hm
      have hs:=mark_dropLast _ (positive_marked hm)
      have ha':value (sourceAt a) (physical m)=(H a m).dropLast:=sourceAt_unary _ _
      change RawParser.verify (mark (value (sourceAt i) (physical m)))
        (mark (value (laneH (Nat.pair 0 a)) (physical m)))=true
      rw [laneH_pair,ha',hs]
      exact hm
    · obtain ⟨r,b,hb⟩:=hn
      refine Or.inr ⟨Nat.pair r b,?_⟩
      simp only [tagG,tagH,tagR]
      exact canonical_negative_on_region U i r b hb

#print axioms laneH_pair
#print axioms laneH_covers
#print axioms canonical_neg_sound
#print axioms canonical_negative_on_region
#print axioms canonical_lane_lcc
end ATG.PaperII.PCMCanonicalLaneLCC
