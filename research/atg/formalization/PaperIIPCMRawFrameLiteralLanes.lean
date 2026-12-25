import PaperIIPCMRawFrameReport
import PaperIIPCMRawFramePolyBound
import PaperIIPCMLiteralLanes1066
set_option maxHeartbeats 900000
namespace ATG.PaperII.PCMRawFrameLiteralLanes
open PaperI.Native SourceModel SourceLCC
open PCMRawFrameAdapterRich PCMRawFrameRegenerate
open SourceVirtualInput (Search)
open PCMLiteralLanes1066
open PCMCanonicalLaneProblem PCMCanonicalLaneLCC PCMFixedLaneSource
open DynamicStages

def family (P:Search)(d:Nat)(HP:SourceContract P d)(r:Nat)(G H:Routine):NegativeFamily where
  negativeCode:=negativeCode P r H
  legal:=legal P d HP r G H
  report:=fun x _ T=>PCMRawFrameReport.report P d r G H x T
  stable:=fun x _ T S=>PCMRawFrameReport.stable P d HP r G H x T S
  coeff:=PCMRawFramePolyBound.coeff d r G H
  degree:=PCMRawFramePolyBound.deg d G H

/-- Actual literal lanes use one fixed source checker P at every lane
ordinal, with only the actual native code generator specialized to
the ordinal and coordinate length. No per-lane choice of a program. -/
def lanes (P:Search)(d:Nat)(HP:SourceContract P d):LiteralLanes where
  R:=fun p=>family P d HP (Nat.unpair p.2).1 (familyAt p.1) (laneH p.2)
  sem:=by
    intro i x p T he _
    change checkOK (negativeCode P (Nat.unpair p.2).1 (laneH p.2) x)
      (PCMRawFrameReport.report P d (Nat.unpair p.2).1 (familyAt p.1) (laneH p.2) x T) ↔ _
    rw [PCMRawFrameReport.verdict P d HP,he]
    rfl
  ready:=by
    intro p x F T he ht
    change PCMRawFrameReport.ticks P d (Nat.unpair p.2).1 (familyAt p.1) (laneH p.2) x≤T at ht
    rw [←he]
    exact PCMRawFrameReport.ready P d HP (Nat.unpair p.2).1 (familyAt p.1) (laneH p.2) x T ht
  time:=by
    intro i p x T
    exact (PCMRawFrameReport.time_le P d HP _ _ _ _).trans (PCMRawFramePolyBound.cap_poly _ _ _ _ _)

theorem lanes_code (P:Search)(d:Nat)(HP:SourceContract P d)(p:Nat×Nat)(x:Word):
    ((lanes P d HP).R p).negativeCode x=
      negativeCode P (Nat.unpair p.2).1 (laneH p.2) x:=rfl

theorem actual_exists:∃ (P:Search)(d:Nat),∃ HP:SourceContract P d,∀ p x,
    ((lanes P d HP).R p).negativeCode x=negativeCode P (Nat.unpair p.2).1 (laneH p.2) x:=by
  obtain ⟨P,d,_,HP⟩:=PCMRawFrameTallyRun.fixed_source
  exact ⟨P,d,HP,fun _ _=>rfl⟩

#print axioms lanes
#print axioms lanes_code
#print axioms actual_exists
end ATG.PaperII.PCMRawFrameLiteralLanes
