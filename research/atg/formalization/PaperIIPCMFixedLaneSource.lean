import PaperIIPCMFixedLaneModel

/-! The fixed-ordinal strengthening survives the genuine raw physical
source projection and actual effective covering family. The conclusion
uses indexed negative lanes (r is an ordinary external integer), not
an unproved uniform variable-ordinal native checker. -/
namespace ATG.PaperII.PCMFixedLaneSource
open PaperI.Native PCMEnum PCMClockedChecker PCMFiniteModel PCMFinite PCMClosure
open PCMFixedLane PCMFixedLaneModel PCMLCCSourceBridge PCMSourceNormalization
open PCMSourceCoverage SourceModel DynamicLCC
open Filter Set
set_option maxHeartbeats 1000000

def sourceLane (r:Nat) (x F c:PaperI.Native.Bits):Bool :=
  RLane r x.length (mark F) (mark c)

theorem source_lane_sound (r:Nat) (x F c:PaperI.Native.Bits)
    (h:sourceLane r x F c=true):sourceNeg x F c=true :=
  lane_sound _ _ _ _ h

theorem source_lane_coverage (U:Ultrafilter Nat) (h:LaneCoverage (asLarge U)):
    ∀ i,(∃ a,(sourceLarge U).mem (fun x=>rawV (value (sourceAt i) x) (value (sourceAt a) x)=true)) ∨
      (∃ r b,(sourceLarge U).mem (fun x=>sourceLane r x (value (sourceAt i) x) (value (sourceAt b) x)=true)) :=by
  intro i
  rcases h (clockedIndex (sourceAt i)) with hp|hn
  · obtain ⟨a,ha⟩:=hp
    refine Or.inl ⟨a,(asLarge U).mono ?_ ha⟩
    intro m hm
    change V (H (clockedIndex (sourceAt i)) m) (H a m)=true at hm
    rw [canonical_H] at hm
    have hs:=mark_dropLast _ (positive_marked hm)
    change RawParser.verify (mark (value (sourceAt i) (physical m)))
      (mark (value (sourceAt a) (physical m)))=true
    have ha' : value (sourceAt a) (physical m)=(H a m).dropLast:=sourceAt_unary _ _
    rw [ha',hs]
    exact hm
  · obtain ⟨r,b,hb⟩:=hn
    refine Or.inr ⟨r,b,(asLarge U).mono ?_ hb⟩
    intro m hm
    have hl:=hm.2.2.2.2
    rw [canonical_H] at hl
    have hs:=mark_dropLast _ (negative_marked (lane_sound _ _ _ _ hl))
    change RLane r (physical m).length (mark (value (sourceAt i) (physical m)))
      (mark (value (sourceAt b) (physical m)))=true
    have hb' : value (sourceAt b) (physical m)=(H b m).dropLast:=sourceAt_unary _ _
    rw [hb',hs]
    simpa only [physical,List.length_replicate] using hl

/-- One actual ultrafilter, original compatibility and coverage, plus
one fixed-ordinal genuine negative lane for each negative coverage
choice. No claim about simultaneous uniform computation of all lanes. -/
theorem source_fixed_lane_lcc (pcm:PCM V FP PS H PC):
    ∃ U:Ultrafilter Nat,(∀ K,(sourceLarge U).mem (fun x=>K≤x.length)) ∧
      LCC (sourceLarge U) (fun j x=>value (sourceAt j) x)
        (fun j x=>value (sourceAt j) x) rawV sourceNeg ∧
      ∀ i,(∃ a,(sourceLarge U).mem (fun x=>rawV (value (sourceAt i) x) (value (sourceAt a) x)=true)) ∨
        (∃ r b,(sourceLarge U).mem (fun x=>sourceLane r x (value (sourceAt i) x) (value (sourceAt b) x)=true)) :=by
  obtain ⟨U,hu,hcomp,hcov⟩:=concrete_lane_lcc pcm
  have hc:Coverage (asLarge U) H H V PCMExecutable.R:=by
    intro i
    rcases hcov i with hp|hn
    · obtain ⟨a,ha⟩:=hp
      exact ⟨a,0,(asLarge U).mono (fun _ hm=>Or.inl hm) ha⟩
    · obtain ⟨r,b,hb⟩:=hn
      exact ⟨0,b,(asLarge U).mono (fun _ hm=>Or.inr (lane_sound _ _ _ _ hm.2.2.2.2)) hb⟩
  exact ⟨U,sourceLarge_unbounded U hu,source_lcc_transfer U ⟨hcomp,hc⟩,
    source_lane_coverage U hcov⟩

#print axioms source_lane_sound
#print axioms source_lane_coverage
#print axioms source_fixed_lane_lcc
end ATG.PaperII.PCMFixedLaneSource
