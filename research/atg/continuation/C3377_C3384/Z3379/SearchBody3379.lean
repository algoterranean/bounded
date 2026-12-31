import SearchStep3379
import GrammarBits3085
import NativeBinder3189
namespace ATG.PAResearch.Z3379
open ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeBinder3189 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

theorem bindSearchShape:
    renameNformula bindRow3189 (dynShape .search (free 4) 0)=dynShape .search (fun e=>.var (e-1)) 1:=by rfl
theorem bindSearchStep:
    renameNformula bindRow3189 (dynStep .search (free 4) 0)=dynStep .search (fun e=>.var (e-1)) 1:=by rfl

include P in
theorem boundSearchShape(q b n T E W F i:A.α):
    Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M E W F)
      (dynShape .search (fun e=>.var (e-1)) 1)↔sShape M q b n T i W:=by
  rw [←bindSearchShape,formulaRename3189]
  have he:(push i (stepEnvI M q b n T A.zero A.zero))∘bindRow3189=stepEnvI M q b n T i A.zero:=by
    funext k;rcases k with _|_|_|_|_|k<;>rfl
  rw [he]
  exact searchShape_exact M q b n T i E W F (C).add0 (add_assoc A C)
include P in
theorem boundSearchStep(q b n T E W F i:A.α):
    Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M E W F)
      (dynStep .search (fun e=>.var (e-1)) 1)↔sStep M q b n T i E W F:=by
  rw [←bindSearchStep,formulaRename3189]
  have he:(push i (stepEnvI M q b n T A.zero A.zero))∘bindRow3189=stepEnvI M q b n T i A.zero:=by
    funext k;rcases k with _|_|_|_|_|k<;>rfl
  rw [he]
  exact searchStep_exact M q b n T i E W F

/- Exact physical .search body of ordinary history in any literal
   PA model; quantifies actual internal rows and steps, including
   actual marked length, output shapes and terminal freeze. -/
include P in
theorem searchBody_exact(q b n T E W F:A.α):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (dynamicBodyFormula .search)↔
    let area:=(M).add ((M).mul ((M).add q (num M 2)) b) ((M).mul (sc M T) (sRowSize M q n T))
    (M).length F=sc M n∧(M).bit n F∧(M).length W=sc M area∧(M).bit area W∧
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (dynInitial .search 0)∧
    (∀i,leP A i T→sShape M q b n T i W)∧(∀i,ltP A i T→sStep M q b n T i E W F):=by
  dsimp only
  let area:=(M).add ((M).mul ((M).add q (num M 2)) b) ((M).mul (sc M T) (sRowSize M q n T))
  change ((M).length F=sc M n∧(M).bit n F∧(M).length W=sc M area∧(M).bit area W∧
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (dynInitial .search 0)∧
    (∀i,leP A i T→Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M E W F)
      (dynShape .search (fun e=>.var (e-1)) 1))∧
    (∀i,leP A i T→ltI M i T→Eval M (push i (stepEnvI M q b n T A.zero A.zero)) (stringsI M E W F)
      (dynStep .search (fun e=>.var (e-1)) 1)))↔_
  apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
  apply and_congr
  · exact forall_congr' (fun i=>imp_congr Iff.rfl (boundSearchShape A P q b n T E W F i))
  · constructor
    · intro h i hi
      exact (boundSearchStep A P q b n T E W F i).mp (h i (lt_le A _ _ hi) ((strictPA3085 A P _ _).mpr hi))
    · intro h i _ hi
      exact (boundSearchStep A P q b n T E W F i).mpr (h i ((strictPA3085 A P _ _).mp hi))

#print axioms bindSearchShape
#print axioms bindSearchStep
#print axioms boundSearchShape
#print axioms boundSearchStep
#print axioms searchBody_exact
end ATG.PAResearch.Z3379
