import NativeBinder3189
import GoodGrammar3181
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeBinder3189 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem boundShapeExact3189(n T W F i:A.α):
    Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M codeW W F)
      (dynShape .decision (fun e=>.var (e-1)) 1)↔shapeI2997 M q b n T i W:=by
  rw [←bindShape3189,formulaRename3189]
  have he:(push i (stepEnvI M q b n T A.zero A.zero))∘bindRow3189=stepEnvI M q b n T i A.zero:=by
    funext k;rcases k with _|_|_|_|_|k<;>rfl
  rw [he]
  exact shapeExact2997 M q b n T i codeW W F (C).add0 (add_assoc A C)
include P in
theorem boundStepExact3189(n T W F i:A.α):
    Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M codeW W F)
      (dynStep .decision (fun e=>.var (e-1)) 1)↔
      Eval M (stepEnvI M q b n T i A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  rw [←bindStep3189,formulaRename3189]
  have he:(push i (stepEnvI M q b n T A.zero A.zero))∘bindRow3189=stepEnvI M q b n T i A.zero:=by
    funext k;rcases k with _|_|_|_|_|k<;>rfl
  rw [he]

include P in
theorem bodyExact3189(n T W F:A.α):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (dynamicBodyFormula .decision)↔
    let area:=A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T))
    (M).length F=A.succ n∧(M).bit n F∧(M).length W=A.succ area∧(M).bit area W∧
    Init3173 A P W n T F∧
    (∀i,leP A i T→shapeI2997 M q b n T i W)∧PrefixSteps3149 A P n T T W F:=by
  dsimp only
  let area:=A.add (rankSize2965 A P q b) (A.mul (sc M T) (width2965 A P q n T))
  change ((M).length F=sc M n∧(M).bit n F∧(M).length W=sc M area∧(M).bit area W∧
    Init3173 A P W n T F∧
    (∀i,leP A i T→Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M codeW W F)
      (dynShape .decision (fun e=>.var (e-1)) 1))∧
    (∀i,leP A i T→ltI M i T→Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M codeW W F)
      (dynStep .decision (fun e=>.var (e-1)) 1)))↔_
  have ha:area=A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)):=by
    unfold area
    rw [scEq3005 A P]
  rw [scEq3005 A P,scEq3005 A P,ha]
  apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
  apply and_congr
  · exact forall_congr' (fun i=>imp_congr Iff.rfl (boundShapeExact3189 A P n T W F i))
  · unfold PrefixSteps3149
    constructor
    · intro h i hi
      exact (boundStepExact3189 A P n T W F i).mp (h i (lt_le A _ _ hi) ((strictPA3085 A P _ _).mpr hi))
    · intro h i _ hi
      exact (boundStepExact3189 A P n T W F i).mpr (h i ((strictPA3085 A P _ _).mp hi))
#print axioms boundShapeExact3189
#print axioms boundStepExact3189
#print axioms bodyExact3189
end ATG.PAResearch.L2781
