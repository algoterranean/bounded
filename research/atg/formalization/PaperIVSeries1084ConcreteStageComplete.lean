import PaperIVSeries1084ConcretePow

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1082
set_option maxHeartbeats 2000000

theorem concrete_stage_literal (l n i : Nat) (X : List Bool)
    (hn:n<2^l) (hi:i<(checkerWitness n).length)
    (h0:val (refK l) (packedReference l n) 4=0)
    (h1:val (refK l) (packedReference l n) 3=1)
    (h10:val (refK l) (packedReference l n) 6=10)
    (hnum:StageNumeric (checkerWitness n).length (refH l) (val (refK l) (packedReference l n)) i)
    (hg:stageGateAccepted
      (push i (numEnv l (checkerWitness n).length (checkerBit n)))
      (strEnv X (packedReference l n)) (kT (free 0)) (hT (free 0))
      (free 1) (fun e=>.var (e-1)) 1) :
    Eval listModel (push i (numEnv l (checkerWitness n).length (checkerBit n)))
      (strEnv X (packedReference l n))
      (stageLiteral (kT (free 0)) (hT (free 0)) (free 1) (fun e=>.var (e-1)) 1) := by
  apply stage_literal_complete
  · unfold kT
    exact stable_add (stable_mul (stable_num _ _) (stable_free _ _)) (stable_num _ _)
  · unfold hT
    exact stable_add (stable_mul (stable_num _ _) (stable_free _ _)) (stable_num _ _)
  · exact stable_free 1 1
  · exact stable_bound 0
  · change 0<refK l
    unfold refK;omega
  · exact h0
  · exact h1
  · exact h10
  · exact hnum
  · exact hg
  · exact concrete_pow_gates l n i X false hn hi
  · exact concrete_pow_gates l n i X true hn hi

end ATG.PaperIVSeries1084
