import InitReach3370
import FixedStatic3362
namespace ATG.PAResearch.L3370
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3253 ATG.PAResearch.L3362
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P

-- Actual blank-to-fallback reachability for the same full historical
-- trace and arbitrary internal horizon T: merely standard finite static
-- code and initialization certificates, no physical trace presumed.
include P in
theorem entryExists3370(raw rank:List Bool)(q b:Nat)(hq:3≤q)(n T F:A.α)
    (hStatic:Eval listModel (fixedNums3362 q b) (fixedWords3362 raw rank) (staticFormula .decision))
    (hF:(M).length F=A.succ n)(hTime:leP A (num M 3) T)
    (hCert:InitCert3370 (raw++[true]) q b):
    ∃W,PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A (raw++[true])) W F∧
      Frame3370 A P (num M q) (num M b) n T (num M 3) (num M 3) W
        (initHead3370 A P 3) (initCell3370 A P 3):=by
  obtain ⟨W,hTrace⟩:=fixedTrace3362 A P raw rank q b n T F hStatic hF
  exact ⟨W,hTrace,initReach3370 A P (raw++[true]) q b hq n T W F hTrace hTime hCert⟩
#print axioms entryExists3370
end ATG.PAResearch.L3370
