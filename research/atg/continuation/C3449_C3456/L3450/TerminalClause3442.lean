import FinalMarker3442
import FlagFold3442
namespace ATG.PAResearch.L3442
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

-- If a represented local-flag history for a clause follows the actual
-- literal-step OR update, then the actual close token identifies
-- existence of a satisfying literal, not just an externally supplied
-- hit bit. Physical state inside matches the final computed flag.
include P in
theorem closeFold3442(raw:List Bool)(q b s0 s1 s2 sYes sFail:Nat)(hit:Bool)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hsYes:sYes≤q+1)(hsFail:sFail≤q+1)
    (n T origin i ip W F L Hf literalTruth:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M (sc M i)) T)(hRaw:RawToken3442 A P n F ip 1 1 2)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s0) ip A.zero)
    (hTable:StdToken3442 raw q b s0 s1 s2 (if hit then sYes else sFail) 1 1 2 2 (if hit then 1 else 2) (if hit then 2 else 1))
    (hMatch:hit=true↔(M).bit L Hf)(hZero:¬(M).bit A.zero Hf)
    (hLocal:∀j,ltP A j L→((M).bit (A.succ j) Hf↔(M).bit j Hf∨(M).bit j literalTruth)):
    (hit=true↔∃j,ltP A j L∧(M).bit j literalTruth)∧
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (sc M (sc M i))) W
      (num M (if hit then sYes else sFail)) (if hit then sc M (sc M (sc M ip)) else sc M (sc M ip))
      (if hit then A.zero else (M).one):=by
  have hBase:(M).bit A.zero Hf↔false=true:=by simp [hZero]
  have hFold:=foldEvents3442 A P L Hf literalTruth L false hBase hLocal (le_refl A C _)
  exact ⟨hMatch.trans (by simpa using hFold),closingToken3442 A P raw q b s0 s1 s2 sYes sFail hit hs0 hs1 hs2 hsYes hsFail
    n T origin i ip W F hTrace hi hRaw hRead hFrame hTable⟩

#print axioms closeFold3442
end ATG.PAResearch.L3442
