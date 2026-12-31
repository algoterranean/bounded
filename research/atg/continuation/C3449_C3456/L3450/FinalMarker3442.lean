import Token3442
namespace ATG.PAResearch.L3442
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

-- Actual outside state with seen=true at final input marker:
-- cap=true returns native terminal YES, cap=false rejected candidate
-- enters actual carry, not terminal global NO.
include P in
theorem finalMarker3442(raw:List Bool)(q b s:Nat)(cap:Bool)(hs:s<q)(hq:22<q)
    (n T origin i W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s) (sc M n) A.zero)
    (hTable:StdVerifyRow3410 raw q b s 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1):
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M i) W
      (num M (if cap then q else 22)) (sc M n) (if cap then A.zero else (M).one):=by
  have hSym:inputSymbolI M n (sc M n) (num M 3) F:=Or.inr (Or.inl ⟨rfl,rfl⟩)
  have him:inputMoveI M (sc M n) (sc M n) (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
  cases cap
  · exact echoStep3426 A P raw q b s 3 2 22 2 1 hs (by omega) n T origin i (sc M n) (sc M n) A.zero (M).one W F
      hTrace hi (zero_le A C _) (le_refl A C _) hSym hRead hFrame hTable (Or.inr (Or.inr ⟨rfl,(zero_add A C _).symm⟩)) him
  · exact echoStep3426 A P raw q b s 3 2 q 1 1 hs (by omega) n T origin i (sc M n) (sc M n) A.zero A.zero W F
      hTrace hi (zero_le A C _) (le_refl A C _) hSym hRead hFrame hTable (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) him

#print axioms finalMarker3442
end ATG.PAResearch.L3442
