import PNP.Intuitionistic.BoundedSAT
import PNP.Intuitionistic.SATNP
import PNP.Intuitionistic.SATIndependence
import PNP.Complexity.UniversalPadding

/-! The concrete runtime interface and its exact consequences.
Every theorem here explicitly requires a real polynomial-time clean-tape
transducer for `BoundedSAT.reduce`. `TotalSATReduction` constructs that
machine, proves its all-input contract, and instantiates these endpoints
with no runtime premise. This module keeps the reusable conditional interface. -/
namespace PNP.Intuitionistic.SATArithmetic.SATReduction

open PNP.Complexity PNP.TM

theorem NPhard_of_reduction_runtime (h : CleanPolyTimeFunction BoundedSAT.reduce) :
    NPhard MachineComplexity.language := by
  have hred : polyReduces UniversalBoundedNP.language MachineComplexity.language :=
    ⟨BoundedSAT.reduce, cleanPolyTimeFunction_polyTimeComputable h,
      fun input => (BoundedSAT.reduce_correct input).symm⟩
  intro L hL
  exact reduces_trans (UniversalBoundedNP.language_NPhard L hL) hred

theorem NPcomplete_of_reduction_runtime (h : CleanPolyTimeFunction BoundedSAT.reduce) :
    NPcomplete MachineComplexity.language :=
  ⟨SATNP.language_inNP, NPhard_of_reduction_runtime h⟩

theorem inP_iff_PeqNP_of_reduction_runtime (h : CleanPolyTimeFunction BoundedSAT.reduce) :
    inP MachineComplexity.language ↔ PeqNP := by
  constructor
  · intro hp
    exact npc_in_p_implies_p_eq_np ⟨_, NPcomplete_of_reduction_runtime h, hp⟩
  · intro hp
    exact hp _ SATNP.language_inNP

theorem truth_iff_PneqNP_of_reduction_runtime (h : CleanPolyTimeFunction BoundedSAT.reduce) (ρ : NEnv) :
    sentence.truth ρ ↔ PneqNP :=
  (MachineComplexity.sentence_truth_iff_not_inP ρ).trans
    (not_congr (inP_iff_PeqNP_of_reduction_runtime h))

theorem independence_of_reduction_runtime (h : CleanPolyTimeFunction BoundedSAT.reduce) (hp : PneqNP) :
    (¬ IS12 [] sentence) ∧ (¬ IS12 [] sentence.neg) :=
  SATIndependence.conditional_independence (fun _ => 0)
    ((truth_iff_PneqNP_of_reduction_runtime h _).mpr hp)

theorem consistency_of_reduction_runtime (h : CleanPolyTimeFunction BoundedSAT.reduce) (hp : PneqNP) :
    (¬ IS12 [sentence] Formula.bot) ∧ (¬ IS12 [sentence.neg] Formula.bot) :=
  SATIndependence.conditional_consistency (fun _ => 0)
    ((truth_iff_PneqNP_of_reduction_runtime h _).mpr hp)

end PNP.Intuitionistic.SATArithmetic.SATReduction
