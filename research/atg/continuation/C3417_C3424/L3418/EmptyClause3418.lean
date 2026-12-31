import BodyRows3418
namespace ATG.PAResearch.L3418
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3402 ATG.PAResearch.L3410
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def StdemptyClause3418(raw:List Bool)(q b:Nat):Prop:=
  StdVerifyRow3410 raw q b 20 1 2 23 2 1 2∧
  StdVerifyRow3410 raw q b 23 1 2 29 2 1 2∧
  StdVerifyRow3410 raw q b 29 1 2 36 2 1 2∧
  StdVerifyRow3410 raw q b 36 1 2 38 2 1 2∧
  StdVerifyRow3410 raw q b 38 1 2 43 2 1 2∧
  StdVerifyRow3410 raw q b 43 2 2 22 2 2 1
include P in
theorem emptyClause3418(raw:List Bool)(q b:Nat)(hq:90<q)(n T start W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hEnd:leP A (rowPlus3418 A P start 6) T)(ho:leP A (num M 1) T)
    (hN:leP A (num M 6) n)
    (hBits:∀k:Nat,k<6→((M).bit (num M k) F ↔ ([false,false,false,false,false,true] : List Bool).getD k false=true))
    (hBase:VerifierFrame3410 A P (num M q) (num M b) n T start W (num M 20) (num M 1) (num M 0))
    (hTable:StdemptyClause3418 raw q b):
    VerifierFrame3410 A P (num M q) (num M b) n T (rowPlus3418 A P start 6) W (num M 22) (num M 6) (num M 1):=by
  have h0:VerifierFrame3410 A P (num M q) (num M b) n T (rowPlus3418 A P start 0) W (num M 20) (num M 1) (num M 0):=by rw [rowZero3418 A P];exact hBase
  rcases hTable with ⟨r0,r1,r2,r3,r4,r5⟩
  have hb0:((M).bit (num M 0) F↔false=true):=hBits 0 (by decide)
  have h1:=bodyStep3418 A P raw q b 20 23 1 2 0 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 0) W F 0
    hTrace (rowLt3418 A P start T 0 6 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 0 6 (by decide)) hN) hb0 h0 r0
  rw [rowSucc3418 A P] at h1
  have hb1:((M).bit (num M 1) F↔false=true):=hBits 1 (by decide)
  have h2:=bodyStep3418 A P raw q b 23 29 1 2 0 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 1) W F 1
    hTrace (rowLt3418 A P start T 1 6 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 1 6 (by decide)) hN) hb1 h1 r1
  rw [rowSucc3418 A P] at h2
  have hb2:((M).bit (num M 2) F↔false=true):=hBits 2 (by decide)
  have h3:=bodyStep3418 A P raw q b 29 36 1 2 0 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 2) W F 2
    hTrace (rowLt3418 A P start T 2 6 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 2 6 (by decide)) hN) hb2 h2 r2
  rw [rowSucc3418 A P] at h3
  have hb3:((M).bit (num M 3) F↔false=true):=hBits 3 (by decide)
  have h4:=bodyStep3418 A P raw q b 36 38 1 2 0 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 3) W F 3
    hTrace (rowLt3418 A P start T 3 6 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 3 6 (by decide)) hN) hb3 h3 r3
  rw [rowSucc3418 A P] at h4
  have hb4:((M).bit (num M 4) F↔false=true):=hBits 4 (by decide)
  have h5:=bodyStep3418 A P raw q b 38 43 1 2 0 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 4) W F 4
    hTrace (rowLt3418 A P start T 4 6 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 4 6 (by decide)) hN) hb4 h4 r4
  rw [rowSucc3418 A P] at h5
  have hb5:((M).bit (num M 5) F↔true=true):=hBits 5 (by decide)
  have h6:=bodyStep3418 A P raw q b 43 22 2 1 0 1 true (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 5) W F 5
    hTrace (rowLt3418 A P start T 5 6 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 5 6 (by decide)) hN) hb5 h5 r5
  rw [rowSucc3418 A P] at h6
  exact h6
#print axioms emptyClause3418
end ATG.PAResearch.L3418
