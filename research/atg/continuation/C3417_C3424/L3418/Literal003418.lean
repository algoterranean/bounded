import BodyRows3418
namespace ATG.PAResearch.L3418
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3402 ATG.PAResearch.L3410
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def Stdliteral003418(raw:List Bool)(q b:Nat):Prop:=
  StdVerifyRow3410 raw q b 20 1 2 23 2 1 2∧
  StdVerifyRow3410 raw q b 23 1 2 29 2 1 2∧
  StdVerifyRow3410 raw q b 29 1 2 36 2 1 2∧
  StdVerifyRow3410 raw q b 36 1 2 38 2 1 2∧
  StdVerifyRow3410 raw q b 38 2 2 44 2 1 2∧
  StdVerifyRow3410 raw q b 44 1 2 52 2 1 2∧
  StdVerifyRow3410 raw q b 52 2 2 57 2 1 2∧
  StdVerifyRow3410 raw q b 57 1 2 64 2 1 2∧
  StdVerifyRow3410 raw q b 64 1 2 72 2 2 2∧
  StdVerifyRow3410 raw q b 72 2 2 77 2 1 2∧
  StdVerifyRow3410 raw q b 77 1 2 84 2 1 2∧
  StdVerifyRow3410 raw q b 84 1 2 33 2 0 1
include P in
theorem literal003418(raw:List Bool)(q b:Nat)(hq:90<q)(n T start W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hEnd:leP A (rowPlus3418 A P start 12) T)(ho:leP A (num M 1) T)
    (hN:leP A (num M 12) n)
    (hBits:∀k:Nat,k<12→((M).bit (num M k) F ↔ ([false,false,false,false,true,false,true,false,false,true,false,false] : List Bool).getD k false=true))
    (hBase:VerifierFrame3410 A P (num M q) (num M b) n T start W (num M 20) (num M 1) (num M 0))
    (hTable:Stdliteral003418 raw q b):
    VerifierFrame3410 A P (num M q) (num M b) n T (rowPlus3418 A P start 12) W (num M 33) (num M 12) (num M 0):=by
  have h0:VerifierFrame3410 A P (num M q) (num M b) n T (rowPlus3418 A P start 0) W (num M 20) (num M 1) (num M 0):=by rw [rowZero3418 A P];exact hBase
  rcases hTable with ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩
  have hb0:((M).bit (num M 0) F↔false=true):=hBits 0 (by decide)
  have h1:=bodyStep3418 A P raw q b 20 23 1 2 0 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 0) W F 0
    hTrace (rowLt3418 A P start T 0 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 0 12 (by decide)) hN) hb0 h0 r0
  rw [rowSucc3418 A P] at h1
  have hb1:((M).bit (num M 1) F↔false=true):=hBits 1 (by decide)
  have h2:=bodyStep3418 A P raw q b 23 29 1 2 0 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 1) W F 1
    hTrace (rowLt3418 A P start T 1 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 1 12 (by decide)) hN) hb1 h1 r1
  rw [rowSucc3418 A P] at h2
  have hb2:((M).bit (num M 2) F↔false=true):=hBits 2 (by decide)
  have h3:=bodyStep3418 A P raw q b 29 36 1 2 0 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 2) W F 2
    hTrace (rowLt3418 A P start T 2 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 2 12 (by decide)) hN) hb2 h2 r2
  rw [rowSucc3418 A P] at h3
  have hb3:((M).bit (num M 3) F↔false=true):=hBits 3 (by decide)
  have h4:=bodyStep3418 A P raw q b 36 38 1 2 0 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 3) W F 3
    hTrace (rowLt3418 A P start T 3 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 3 12 (by decide)) hN) hb3 h3 r3
  rw [rowSucc3418 A P] at h4
  have hb4:((M).bit (num M 4) F↔true=true):=hBits 4 (by decide)
  have h5:=bodyStep3418 A P raw q b 38 44 1 2 0 0 true (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 4) W F 4
    hTrace (rowLt3418 A P start T 4 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 4 12 (by decide)) hN) hb4 h4 r4
  rw [rowSucc3418 A P] at h5
  have hb5:((M).bit (num M 5) F↔false=true):=hBits 5 (by decide)
  have h6:=bodyStep3418 A P raw q b 44 52 1 2 0 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 5) W F 5
    hTrace (rowLt3418 A P start T 5 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 5 12 (by decide)) hN) hb5 h5 r5
  rw [rowSucc3418 A P] at h6
  have hb6:((M).bit (num M 6) F↔true=true):=hBits 6 (by decide)
  have h7:=bodyStep3418 A P raw q b 52 57 1 2 0 0 true (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 6) W F 6
    hTrace (rowLt3418 A P start T 6 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 6 12 (by decide)) hN) hb6 h6 r6
  rw [rowSucc3418 A P] at h7
  have hb7:((M).bit (num M 7) F↔false=true):=hBits 7 (by decide)
  have h8:=bodyStep3418 A P raw q b 57 64 1 2 0 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 7) W F 7
    hTrace (rowLt3418 A P start T 7 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 7 12 (by decide)) hN) hb7 h7 r7
  rw [rowSucc3418 A P] at h8
  have hb8:((M).bit (num M 8) F↔false=true):=hBits 8 (by decide)
  have h9:=bodyStep3418 A P raw q b 64 72 2 2 0 1 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 8) W F 8
    hTrace (rowLt3418 A P start T 8 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 8 12 (by decide)) hN) hb8 h8 r8
  rw [rowSucc3418 A P] at h9
  have hb9:((M).bit (num M 9) F↔true=true):=hBits 9 (by decide)
  have h10:=bodyStep3418 A P raw q b 72 77 1 2 1 1 true (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 9) W F 9
    hTrace (rowLt3418 A P start T 9 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 9 12 (by decide)) hN) hb9 h9 r9
  rw [rowSucc3418 A P] at h10
  have hb10:((M).bit (num M 10) F↔false=true):=hBits 10 (by decide)
  have h11:=bodyStep3418 A P raw q b 77 84 1 2 1 1 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 10) W F 10
    hTrace (rowLt3418 A P start T 10 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 10 12 (by decide)) hN) hb10 h10 r10
  rw [rowSucc3418 A P] at h11
  have hb11:((M).bit (num M 11) F↔false=true):=hBits 11 (by decide)
  have h12:=bodyStep3418 A P raw q b 84 33 0 1 1 0 false (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) n T (rowPlus3418 A P start 11) W F 11
    hTrace (rowLt3418 A P start T 11 12 (by decide) hEnd) ho
    (lt_le_trans A C _ _ _ (numLt3362 A P 11 12 (by decide)) hN) hb11 h11 r11
  rw [rowSucc3418 A P] at h12
  exact h12
#print axioms literal003418
end ATG.PAResearch.L3418
