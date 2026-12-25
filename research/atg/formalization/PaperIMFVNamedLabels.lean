import PaperIMFVSourceLabelProgram

/-! Exact complete AND/OR label acquisition at the named least-dyadic
parameters, for every standard coordinate. No new advice or count. -/
namespace PaperI.MFV
open PaperI.Native ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.CanonicalStrings ATGPaperIIIPureBitLength ATGPaperIIITrace
noncomputable section

def namedLabelsProg (q : Nat) (t : AProgram) : AProgram :=
  sourceLabelProg q (leafCountProg q t) t (hostHeightProg q t) (hostPowerProg q t)

theorem namedLabelsProg_run (G : AdviceSeed) (q : Nat) (t : AProgram) (i : Nat) (X : Bits) :
    sr G (namedLabelsProg q t) i=
      trim (heapLabels (mfvHost q X (nr G t i) (bitlen (nr G t i-1)) (bitlen ((nr G t i+1)*q)))) := by
  unfold namedLabelsProg
  rw [sourceLabelProg_run G q _ _ _ _ i (bitlen (nr G t i-1)) X]
  · rw [hostHeightProg_run]
  · rw [leafCountProg_run,hostHeightProg_run]
  · rw [hostPowerProg_run,hostHeightProg_run]

#print axioms namedLabelsProg_run
end
end PaperI.MFV
