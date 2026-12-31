import MeasureFromBlank3386
import FixedStatic3362
namespace ATG.PAResearch.L3386
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3253 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P

-- Genuine constructed history from fixed standard static/row certs,
-- actual raw F in arbitrary PA. Same physical trace contains complete
-- measured width after n+5 rows, independent of n being standard.
include P in
theorem measureExists3386(raw rank:List Bool)(q b:Nat)(hq:6<q)(n T F:A.α)
    (hStatic:Eval listModel (fixedNums3362 q b) (fixedWords3362 raw rank) (staticFormula .decision))
    (hF:(M).length F=A.succ n)
    (hTime:ltP A (A.add (num M 4) n) T)(hSize:leP A (A.succ n) T)
    (hInit:InitCert3370 (raw++[true]) q b)(hEntry:StdEntry3378 (raw++[true]) q b)
    (hMeasure:StdMeasure3378 (raw++[true]) q b):
    let row:=A.succ (A.add (num M 4) n)
    let q':=num M q
    let b':=num M b
    ∃W,PrefixGood3253 A P q' b' n T T (embedWord2973 A (raw++[true])) W F∧
      (M).bit (stateAtI M q' b' n T row (num M 6)) W∧
      (M).bit (inputAtI M q' b' n T row (A.succ n)) W∧
      (M).bit (headAtI M q' b' n T row (num M 3) n) W∧
      (∀p,ltP A p n→ oneBits3346 A P W (cellAtI M q' b' n T row (num M 3) (A.succ p)))∧
      twoBits3346 A P W (cellAtI M q' b' n T row (num M 3) A.zero)∧
      twoBits3346 A P W (cellAtI M q' b' n T row (num M 3) (A.succ n)):=by
  obtain ⟨W,hTrace⟩:=fixedTrace3362 A P raw rank q b n T F hStatic hF
  exact ⟨W,hTrace,measuredFromBlank3386 A P _ q b hq n T W F hTrace hTime hSize hInit hEntry hMeasure⟩
#print axioms measureExists3386
end ATG.PAResearch.L3386
