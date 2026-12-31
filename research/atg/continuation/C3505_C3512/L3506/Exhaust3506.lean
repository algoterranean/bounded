import Overflow3506
namespace ATG.PAResearch.L3506
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3498 ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

local notation "K" => num M 3

-- Actual checkwidth sees the measured width's right sentinel.
-- This is the literal integrated outer fallback-status state 5,
-- not the global NO terminal (flag tape proof remains separate).
include P in
theorem exhaustWidth3506(raw:List Bool)(q b:Nat)(hq:28<q)
 (n T i ip W F:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hip:leP A ip (sc M n))(hWidth:leP A (sc M n) T)
 (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M 28)) W)
 (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i ip) W)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J (sc M n)) W)
 (hWidthHead:(M).bit (headAtI M (num M q) (num M b) n T i K (sc M n)) W)
 (hMeasure:Measured3394 A P (num M q) (num M b) n T i n W)
 (hRight:pairAtI M W (cellAtI M (num M q) (num M b) n T i J (sc M n)) (num M 2))
 (hTable:∀a:Nat,a≤3→StdWidthRow3426 raw q b 28 a 2 2 5 2 1 1):
 EchoFrame3426 A P (num M q) (num M b) n T i (sc M i) W (num M 5) ip (sc M n):=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hIM:inputMoveI M ip ip (num M 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hm:moveI M (sc M n) (sc M n) (num M 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hWR:pairAtI M W (cellAtI M (num M q) (num M b) n T i K (sc M n)) (num M 2):=by
  rw [scEq3005 A P]
  exact Or.inr (Or.inr ⟨rfl,hMeasure.2.2.1,hMeasure.2.2.2⟩)
 obtain ⟨hs,hin,hh,_,hw,hKeep⟩:=widthStep3426 A P raw q b 28 a 2 2 5 2 1 1 (by omega) (by omega)
  n T i ip ip (sc M n) (sc M n) (sc M n) W F hTrace hi hWidth hip hSt hIn hSym hHead hRight hWidth hWidthHead hWR (hTable a ha) hm hIM
 refine ⟨hs,hin,hh,fun p hp=>?_⟩
 by_cases he:p=sc M n
 · subst p;exact pairBits3269 A P W W _ _ (num M 2) hRight hw
 · exact hKeep p hp he
#print axioms exhaustWidth3506
end ATG.PAResearch.L3506
