import PaperIMFVNamedSource

/-! The represented source hypothesis in guarded_mfv_implies_prefix
is now discharged by the actual physical constructor. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.GuardedAdviceModClosure ATG.NonstandardArithmetic ATG.CanonicalStrings
open ATGPaperIIITrace Filter PaperI.Native
noncomputable section
set_option maxHeartbeats 1500000

def sourceFor (G : AdviceSeed) (q : Nat) (t : (hull G).Num) : AProgram :=
  namedSourceProg q (nName G t) .input

theorem actual_named_mfv_implies_prefix (G : AdviceSeed) (q : Nat) (hq:q=2∨q=3)
    (t : (hull G).Num) :
    PosMFV (hull G) (namedStr G (sourceFor G q t))→MPrefix G q t := by
  apply guarded_mfv_implies_prefix G q hq t (hostPowerProg q (nName G t)) (sourceFor G q t)
    (fun i=>bitlen (nr G (nName G t) i-1)) (fun i=>bitlen ((nr G (nName G t) i+1)*q))
  apply Filter.Eventually.of_forall
  intro i
  refine ⟨hostPowerProg_run _ _ _ _,(bitlen_pred_size _).1,(bitlen_size _).1,?_⟩
  exact namedSourceProg_run G q hq (nName G t) .input i

#print axioms actual_named_mfv_implies_prefix
end
end PaperI.MFV
