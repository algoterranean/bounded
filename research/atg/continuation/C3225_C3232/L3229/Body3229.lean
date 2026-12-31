import NativeBinder3189
import GoodGrammar3181
namespace ATG.PAResearch.L3229
open ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeBinder3189 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P


include P in
theorem boundShape3229(q b n T E W F i:A.α):
    Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M E W F)
      (dynShape .decision (fun e=>.var (e-1)) 1)↔shapeI2997 M q b n T i W:=by
  rw [←bindShape3189,formulaRename3189]
  have he:(push i (stepEnvI M q b n T A.zero A.zero))∘bindRow3189=stepEnvI M q b n T i A.zero:=by
    funext k;rcases k with _|_|_|_|_|k<;>rfl
  rw [he]
  exact shapeExact2997 M q b n T i E W F (C).add0 (add_assoc A C)
include P in
theorem boundStep3229(q b n T E W F i:A.α):
    Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M E W F)
      (dynStep .decision (fun e=>.var (e-1)) 1)↔
      Eval M (stepEnvI M q b n T i A.zero) (stringsI M E W F) (dynStep .decision (free 4) 0):=by
  rw [←bindStep3189,formulaRename3189]
  have he:(push i (stepEnvI M q b n T A.zero A.zero))∘bindRow3189=stepEnvI M q b n T i A.zero:=by
    funext k;rcases k with _|_|_|_|_|k<;>rfl
  rw [he]

include P in
theorem bodyExact3229(q b n T E W F:A.α):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (dynamicBodyFormula .decision)↔
    let area:=A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T))
    (M).length F=A.succ n∧(M).bit n F∧(M).length W=A.succ area∧(M).bit area W∧
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (dynInitial .decision 0)∧
    (∀i,leP A i T→shapeI2997 M q b n T i W)∧(∀i,ltP A i T→Eval M (stepEnvI M q b n T i A.zero) (stringsI M E W F) (dynStep .decision (free 4) 0)):=by
  dsimp only
  let area:=A.add (rankSize2965 A P q b) (A.mul (sc M T) (width2965 A P q n T))
  change ((M).length F=sc M n∧(M).bit n F∧(M).length W=sc M area∧(M).bit area W∧
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (dynInitial .decision 0)∧
    (∀i,leP A i T→Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M E W F)
      (dynShape .decision (fun e=>.var (e-1)) 1))∧
    (∀i,leP A i T→ltI M i T→Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M E W F)
      (dynStep .decision (fun e=>.var (e-1)) 1)))↔_
  have ha:area=A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)):=by
    unfold area
    rw [scEq3005 A P]
  rw [scEq3005 A P,scEq3005 A P,ha]
  apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
  apply and_congr
  · exact forall_congr' (fun i=>imp_congr Iff.rfl (boundShape3229 A P q b n T E W F i))
  · constructor
    · intro h i hi
      exact (boundStep3229 A P q b n T E W F i).mp (h i (lt_le A _ _ hi) ((strictPA3085 A P _ _).mpr hi))
    · intro h i _ hi
      exact (boundStep3229 A P q b n T E W F i).mpr (h i ((strictPA3085 A P _ _).mp hi))
#print axioms boundShape3229
#print axioms boundStep3229
#print axioms bodyExact3229
end ATG.PAResearch.L3229
