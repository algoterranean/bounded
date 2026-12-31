import BodyRows3418
namespace ATG.PAResearch.L3418
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3402 ATG.PAResearch.L3410
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P


def StdCarry3418(raw:List Bool)(q b:Nat):Prop:=
  (∀a:Nat,a≤3→StdVerifyRow3410 raw q b 33 a 2 22 2 2 1)∧
  (∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1)

-- Genuine fallback transition from a failed empty witness. Both scanner
-- branches rejoin at state22 and proceed to state28 (checkwidth).
include P in
theorem leftToCarry3418(raw:List Bool)(q b:Nat)(hq:33<q)
    (n T i p W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(hp:leP A p n)
    (hBase:VerifierFrame3410 A P (num M q) (num M b) n T i W (num M 33) (sc M p) A.zero)
    (hTable:StdCarry3418 raw q b):
    VerifierFrame3410 A P (num M q) (num M b) n T (sc M i) W (num M 22) (sc M p) (M).one:=by
  obtain ⟨a,_,ha,hSym⟩:=nonleftSymbol3410 A P n p F hp
  have hIP:leP A (sc M p) (sc M n):=by
    rw [scEq3005 A P,scEq3005 A P]
    obtain ⟨d,hd⟩:=hp
    exact ⟨d,by rw [succ_add A C,hd]⟩
  have hIM:inputMoveI M (sc M p) (sc M p) (num M 1) (sc M n):=
    Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
  have hMove:moveI M A.zero (M).one (num M 2):=Or.inr (Or.inr ⟨rfl,(zero_add A C _).symm⟩)
  exact verifyMarkerStep3410 A P raw q b 33 a 22 2 1 hq (by omega)
    n T i (sc M p) (sc M p) A.zero (M).one W F hTrace hi (zero_le A C _) hIP hSym
    (Or.inl rfl) hBase (hTable.1 a ha) hMove hIM

include P in
theorem carryToWidth3418(raw:List Bool)(q b:Nat)(hq:33<q)
    (n T i p W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(hp:leP A p n)(ho:leP A (M).one T)
    (hBase:VerifierFrame3410 A P (num M q) (num M b) n T i W (num M 22) (sc M p) (M).one)
    (hTable:StdCarry3418 raw q b):
    VerifierFrame3410 A P (num M q) (num M b) n T (sc M i) W (num M 28) (sc M p) (M).one:=by
  obtain ⟨a,_,ha,hSym⟩:=nonleftSymbol3410 A P n p F hp
  have hIP:leP A (sc M p) (sc M n):=by
    rw [scEq3005 A P,scEq3005 A P]
    obtain ⟨d,hd⟩:=hp
    exact ⟨d,by rw [succ_add A C,hd]⟩
  have hIM:inputMoveI M (sc M p) (sc M p) (num M 1) (sc M n):=
    Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
  have hMove:moveI M (M).one (M).one (num M 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
  exact verifyMarkerStep3410 A P raw q b 22 a 28 1 1 (by omega) (by omega)
    n T i (sc M p) (sc M p) (M).one (M).one W F hTrace hi ho hIP hSym
    (Or.inr rfl) hBase (hTable.2 a ha) hMove hIM
#print axioms leftToCarry3418
#print axioms carryToWidth3418
end ATG.PAResearch.L3418
