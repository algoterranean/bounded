import LiveGood3253
import NativeBinder3189
namespace ATG.PAResearch.L3253
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.NativeBinder3189 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
-- Same original physical area, initializer, row shape and transition syntax,
-- except the verified prefix bound is a free internal index.
def prefixFormula3253:Formula :=
  let area:=add dynRankSize (mul (succ dynT) (dynRowSize .decision))
  .and (staticFormula .decision)
    ((PaperI.NativeFormula.and (eq (len 2) (succ dynN))
    (PaperI.NativeFormula.and (bit dynN 2)
      (PaperI.NativeFormula.and (eq (len 1) (succ area))
        (PaperI.NativeFormula.and (bit area 1)
          (PaperI.NativeFormula.and (dynInitial .decision)
            (PaperI.NativeFormula.and (all (free 4) (dynShape .decision))
              (all (free 4) fun j=>imp (lt j (free 4)) (dynStep .decision j)))))))) 0)
structure PrefixGood3253(q b n T k e W F:A.α):Prop where
  static:Static3229 A P q b e W
  lenF:(M).length F=A.succ n
  markF:(M).bit n F
  lenW:(M).length W=A.succ (A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)))
  markW:(M).bit (A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T))) W
  init:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .decision 0)
  shape:∀i,leP A i k→shapeI2997 M q b n T i W
  step:∀i,ltP A i k→Eval M (stepEnvI M q b n T i A.zero) (stringsI M e W F) (dynStep .decision (free 4) 0)
include P in
theorem prefixExact3253(q b n T k e W F:A.α):
    Eval M (stepEnvI M q b n T k A.zero) (stringsI M e W F) prefixFormula3253↔
    PrefixGood3253 A P q b n T k e W F:=by
  unfold prefixFormula3253
  let area:=A.add (rankSize2965 A P q b) (A.mul (sc M T) (width2965 A P q n T))
  change (Eval M (stepEnvI M q b n T k A.zero) (stringsI M e W F) (staticFormula .decision)∧
    ((M).length F=sc M n∧(M).bit n F∧(M).length W=sc M area∧(M).bit area W∧
      Eval M (stepEnvI M q b n T k A.zero) (stringsI M e W F) (dynInitial .decision 0)∧
      (∀i,leP A i k→Eval M (push i (stepEnvI M q b n T k A.zero)) (stringsI M e W F)
        (dynShape .decision (fun e=>.var (e-1)) 1))∧
      (∀i,leP A i k→ltI M i k→Eval M (push i (stepEnvI M q b n T k A.zero)) (stringsI M e W F)
        (dynStep .decision (fun e=>.var (e-1)) 1))))↔_
  have ha:area=A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T)):=by unfold area;rw [scEq3005 A P]
  rw [scEq3005 A P,scEq3005 A P,ha]
  have stat:Eval M (stepEnvI M q b n T k A.zero) (stringsI M e W F) (staticFormula .decision)↔Static3229 A P q b e W:=by
    unfold Static3229
    exact formula_local _ (staticFormula_scoped .decision)
      (by intro j hj;interval_cases j<;>rfl)
      (by intro j hj;interval_cases j<;>rfl)
  have init:Eval M (stepEnvI M q b n T k A.zero) (stringsI M e W F) (dynInitial .decision 0)↔
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .decision 0):=by
    rfl
  have shape(i:A.α):Eval M (push i (stepEnvI M q b n T k A.zero)) (stringsI M e W F)
        (dynShape .decision (fun e=>.var (e-1)) 1)↔shapeI2997 M q b n T i W:=by
    rw [←bindShape3189,formulaRename3189]
    have he:(push i (stepEnvI M q b n T k A.zero))∘bindRow3189=stepEnvI M q b n T i A.zero:=by
      funext j;rcases j with _|_|_|_|_|j<;>rfl
    rw [he]
    exact shapeExact2997 M q b n T i e W F (C).add0 (add_assoc A C)
  have step(i:A.α):Eval M (push i (stepEnvI M q b n T k A.zero)) (stringsI M e W F)
        (dynStep .decision (fun e=>.var (e-1)) 1)↔Eval M (stepEnvI M q b n T i A.zero) (stringsI M e W F)
        (dynStep .decision (free 4) 0):=by
    rw [←bindStep3189,formulaRename3189]
    have he:(push i (stepEnvI M q b n T k A.zero))∘bindRow3189=stepEnvI M q b n T i A.zero:=by
      funext j;rcases j with _|_|_|_|_|j<;>rfl
    rw [he]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    exact ⟨stat.mp h0,h1,h2,h3,h4,init.mp h5,fun i hi=>(shape i).mp (h6 i hi),
      fun i hi=>(step i).mp (h7 i (lt_le A _ _ hi) ((strictPA3085 A P _ _).mpr hi))⟩
  · intro h
    exact ⟨stat.mpr h.static,h.lenF,h.markF,h.lenW,h.markW,init.mpr h.init,
      fun i hi=>(shape i).mpr (h.shape i hi),
      fun i _ hi=>(step i).mpr (h.step i ((strictPA3085 A P _ _).mp hi))⟩
#print axioms prefixExact3253
end ATG.PAResearch.L3253
