import StrokeThree3426
namespace ATG.PAResearch.L3426
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2
local notation "K" => num M 3
open ATG.PAResearch.L3410


-- Actual cap-check/rewind row: input stationary, candidate head moves
-- left from positive internal h=sc p, echoes actual selected bit/trit.
-- In the cap-check state the row certificate selects new cap flag;
-- in rewind state it retains flag and mode until origin sentinel.
include P in
theorem verifierLeft3426(raw:List Bool)(q b s dst tr:Nat)(hs:s<q)(hd:dst≤q+1)
    (n T origin i ip p W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A (sc M p) T)(hip:leP A ip (sc M n))
    (ha:∃a:Nat,a≤3∧inputSymbolI M n ip (num M a) F)
    (hOrig:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (sc M p)) (num M tr))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s) ip (sc M p))
    (hTable:∀a:Nat,a≤3→StdVerifyRow3410 raw q b s a tr dst tr 0 1):
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M i) W (num M dst) ip p:=by
  obtain ⟨a,hA,hSym⟩:=ha
  exact echoStep3426 A P raw q b s a tr dst 0 1 hs hd n T origin i ip ip (sc M p) p W F hTrace hi ho hip hSym hOrig hFrame (hTable a hA)
    (Or.inl ⟨rfl,Or.inr rfl⟩) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))

-- Actual rewind origin sentinel changes mode to inside clause, keeps
-- same input and head0 while retaining accumulated hit/cap/seen flags.
include P in
theorem verifierOrigin3426(raw:List Bool)(q b s dst:Nat)(hs:s<q)(hd:dst≤q+1)
    (n T origin i ip W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(hip:leP A ip (sc M n))
    (ha:∃a:Nat,a≤3∧inputSymbolI M n ip (num M a) F)
    (hOrig:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s) ip A.zero)
    (hTable:∀a:Nat,a≤3→StdVerifyRow3410 raw q b s a 2 dst 2 1 1):
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M i) W (num M dst) ip A.zero:=by
  obtain ⟨a,hA,hSym⟩:=ha
  exact echoStep3426 A P raw q b s a 2 dst 1 1 hs hd n T origin i ip ip A.zero A.zero W F hTrace hi (zero_le A C _) hip hSym hOrig hFrame (hTable a hA)
    (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
#print axioms verifierLeft3426
#print axioms verifierOrigin3426
end ATG.PAResearch.L3426
