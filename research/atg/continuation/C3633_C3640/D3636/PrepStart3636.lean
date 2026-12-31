import PrepMoves3636
namespace ATG.PAResearch.D3604
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580 ATG.PAResearch.D3588 ATG.PAResearch.D3596
open ATG.PAResearch.L3386 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

def CopySeed3636(q b n T original row W S old4 ip:A.α):Prop:=
 (M).bit (stateAtI M q b n T row S) W∧(M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row (num M 0) (sc M A.zero)) W∧
 twoBits3346 A P W (cellAtI M q b n T row (num M 0) A.zero)∧
 (∀p,ltP A A.zero p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T row (num M 0) p))∧
 (M).bit (headAtI M q b n T row (num M 4) old4) W∧RowCells3572 A P q b n T original row W (num M 4)∧
 PrepQuiet3636 A P q b n T row W
include P in
theorem actualPrepStart3636(q b n T e W F i s ip:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:PrepTable3636 A P q b e W (prepState3636 A P 0) (prepState3636 A P 1) (num M 2) (some (num M 2)) (num M 2) A.zero)
 (hq:ltP A (prepState3636 A P 0) q)(hi:ltP A i T)(hSize:leP A (sc M s) T)(hip:leP A ip (sc M n))
 (hs:(M).bit (stateAtI M q b n T i (prepState3636 A P 0)) W)(hI:(M).bit (inputAtI M q b n T i ip) W)
 (hh0:(M).bit (headAtI M q b n T i (num M 0) A.zero) W)
 (hZero:∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T i (num M 0) p))
 (hStage:MarkedEchoFrame3564 A P q b n T i W s (sc M s) 4)
 (hQuiet:PrepQuiet3636 A P q b n T i W):
 CopySeed3636 A P q b n T i (sc M i) W (prepState3636 A P 1) s ip:=by
 have hc:pairAtI M W (cellAtI M q b n T i (num M 4) (sc M s)) (num M 2):=by
   rw [scEq3005 A P];exact Or.inr (Or.inr ⟨rfl,hStage.2.2.2.1,hStage.2.2.2.2⟩)
 obtain ⟨hs',hI',hh0',hc0,hKeep,hh4',hCells,hQuiet'⟩:=actualPrepCopy3636 A P q b n T e W F i (prepState3636 A P 0) (prepState3636 A P 1) (num M 2) (num M 2) A.zero (sc M s) s ip hTrace hTable hq hi (zero_le A C _) hSize hip hs hI hh0 hStage.1 rfl hc hQuiet
 have hTwo:twoBits3346 A P W (cellAtI M q b n T (sc M i) (num M 0) A.zero):=by
   rcases hc0 with h|h|h
   · have he:2=0:=numInj2981 A P h.1
     omega
   · have h1:num M 1=(M).one:=zero_add A C _
     have he:2=1:=numInj2981 A P (h.1.trans h1.symm)
     omega
   · exact ⟨h.2.1,h.2.2⟩
 refine ⟨hs',hI',hh0',hTwo,?_,hh4',hCells,hQuiet'⟩
 intro p hp hpt
 have hne:p≠A.zero:=by intro he;exact not_lt_zero A C _ (he ▸ hp)
 obtain ⟨h0,h1⟩:=hKeep p hpt hne
 exact ⟨fun hb=>(hZero p hpt).1 (h0.mpr hb),fun hb=>(hZero p hpt).2 (h1.mpr hb)⟩
#print axioms actualPrepStart3636
end ATG.PAResearch.D3604
