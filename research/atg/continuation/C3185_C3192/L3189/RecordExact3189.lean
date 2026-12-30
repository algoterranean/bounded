import Body3189
import FirstRecord3173
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode PaperI.TerminalFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
include P in
theorem staticTransport3189(n T W F:A.α):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (staticFormula .decision)↔
      Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision):=by
  apply formula_local (staticFormula .decision) (staticFormula_scoped .decision)
  · intro i hi
    have he:i=0∨i=1:=by omega
    rcases he with rfl|rfl <;> rfl
  · intro i hi
    have he:i=0∨i=1:=by omega
    rcases he with rfl|rfl <;> rfl

include P in
theorem recordExact3189(n T W F:A.α)(v:Bool):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW W F) (firstRecord v)↔
    let area:=A.add (rankSize2965 A P q b) (A.mul (A.succ T) (width2965 A P q n T))
    Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
    ((M).length F=A.succ n∧(M).bit n F∧(M).length W=A.succ area∧(M).bit area W∧Init3173 A P W n T F∧
      (∀i,leP A i T→shapeI2997 M q b n T i W)∧PrefixSteps3149 A P n T T W F)∧
    (ltP A A.zero T∧∀i,ltP A i T→LiveRow3181 A P n T i W)∧
    (M).bit (stateAtI M q b n T T (if v then q else sc M q)) W:=by
  rw [firstRecordExact3173 A P n T W F v]
  unfold validNativeTraceFormula
  change ((Eval M _ _ (staticFormula .decision)∧Eval M _ _ (dynamicBodyFormula .decision))∧_∧_)↔_
  constructor
  · rintro ⟨⟨hst,hbody⟩,hlive,hbit⟩
    exact ⟨(staticTransport3189 A P n T W F).mp hst,(bodyExact3189 A P n T W F).mp hbody,hlive,hbit⟩
  · rintro ⟨hst,hbody,hlive,hbit⟩
    exact ⟨⟨(staticTransport3189 A P n T W F).mpr hst,(bodyExact3189 A P n T W F).mpr hbody⟩,hlive,hbit⟩
#print axioms staticTransport3189
#print axioms recordExact3189
end ATG.PAResearch.L2781
