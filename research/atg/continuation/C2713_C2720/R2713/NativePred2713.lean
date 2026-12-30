import Prediction2713
import Native2652
namespace R2713
open ATG.PaperII ATG.G2652
namespace Native
open ATG.G2652.Native

/-- Same actual first/second repeated-witness observation tree as G2652.
Predictor parameters affect error coding only, never the underlying path. -/
def predTree (p p0 p1 : Bool) : PredTree Z :=
  .ask Prod.fst p
    (.ask Prod.snd p0 (.leaf (some (false,false))) (.leaf (some (false,true))))
    (.ask Prod.snd p1 (.leaf (some (true,false))) (.leaf (some (true,true))))

theorem erase_predTree (p p0 p1 : Bool) : (predTree p p0 p1).erase=tree := rfl

theorem native_replay (f : Word) (z : Z) (p p0 p1 : Bool) (hz : W f z=true) :
    (predTree p p0 p1).erase.trace z 2=reuse S c (W f) (false,(false,false)) [false,true] z 3 [] := by
  rw [erase_predTree,tree_exact,exact_repeat f z hz]

theorem native_biased_accept (f : Word) (z : Z) (p p0 p1 : Bool)
    (hz : W f z=true) (h : weight ((predTree p p0 p1).mask z 2)=0 ∨
        weight ((predTree p p0 p1).mask z 2)=2) :
    tailSolve (W f) (predTree p p0 p1) 2 0=true := by
  apply tailSolve_complete (W f) (predTree p p0 p1) z z 2 0
  · rw [erase_predTree,tree_exact]
  · exact hz
  · omega

theorem native_balanced_miss : tailSolve (W positive) (predTree false false false) 2 0=false := by decide
theorem native_other_prediction_hit : tailSolve (W positive) (predTree true false false) 2 0=true := by decide
theorem native_unsat_all_predictions (p p0 p1 : Bool) :
    tailSolve (W negative) (predTree p p0 p1) 2 2=false := by cases p <;> cases p0 <;> cases p1 <;> decide

#print axioms erase_predTree
#print axioms native_replay
#print axioms native_biased_accept
#print axioms native_balanced_miss
#print axioms native_other_prediction_hit
#print axioms native_unsat_all_predictions
end Native
end R2713
