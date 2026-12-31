import RoundInit3596
namespace ATG.PAResearch.D3596
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580 ATG.PAResearch.D3588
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


include P in
theorem actualRoundStep3596(K x r q b n T original row e W F j m ip h3 h4:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (init:InitTables3596 A P q b e W j parity)
 (tab:BlockTables3580 A P q b e W j parity)
 (tail:TailTables3588 A P q b e W j (roundState3564 A P (A.succ j) 0) parity)
 (hLive:∀p:Nat,p<6→ltP A (roundState3564 A P j p) q)
 (hDiv:DivRel A x m K r)(hTime:leP A (A.add row (roundCost3532 A P x K)) T)
 (hX:leP A (A.succ x) T)(hM:leP A (A.succ m) T)(hK:leP A (A.succ K) T)
 (hip:leP A ip (sc M n))(hh3:leP A h3 T)(hh4:leP A h4 T)
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T original (num M 1) (A.succ p)))
 (hLeft:twoBits3346 A P W (cellAtI M q b n T original (num M 1) A.zero))
 (hRight:twoBits3346 A P W (cellAtI M q b n T original (num M 1) (A.succ m)))
 (hFrame:RoundFrame3596 A P q b n T original row W (roundState3564 A P j 0) x ip h3 h4 parity):
 RoundFrame3596 A P q b n T original (A.add row (roundCost3532 A P x K)) W (roundState3564 A P (A.succ j) 0) K ip h3 h4 (!parity):=by
 let t:=sc M row
 let z:=A.add row (roundCost3532 A P x K)
 have hC:ltP A A.zero (roundCost3532 A P x K):=lt_le_trans A C _ _ _ (numeralLt3532 A P 0 5 (by decide)) (add_ge_left A _ _)
 have hrow:=add_lt_mono_left A C _ _ row hC
 rw [(C).add0] at hrow
 have hi:ltP A row T:=lt_le_trans A C _ _ _ hrow hTime
 have hOne:leP A (sc M A.zero) T:=by
   rw [scEq3005 A P]
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr (succ_pos A C x)) hX
 obtain ⟨hBlock,hsKeep,hbKeep,h3Keep,h4Keep⟩:=actualRoundInit3596 A P q b n T original row e W F j x m ip h3 h4 parity hTrace init (hLive 0 (by decide)) hi hip hOne hh3 hh4 hFrame
 obtain ⟨_,_,hSrc,hSrcZ,_,_,_,_,_,_,_,_⟩:=hFrame
 have hsData:∀p,ltP A p x→ oneBits3346 A P W (cellAtI M q b n T t (srcLane3540 A P parity) (A.succ p)):=by
   intro p hp
   exact rowOne3588 A P q b n T row t W _ _ (le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hX)) hsKeep (hSrc.2.1 p hp)
 have hsL:=rowTwo3588 A P q b n T row t W (srcLane3540 A P parity) A.zero (zero_le A C _) hsKeep hSrc.2.2.1
 have hsR:=rowTwo3588 A P q b n T row t W (srcLane3540 A P parity) (A.succ x) hX hsKeep hSrc.2.2.2
 have hsZ:∀p,ltP A (A.succ x) p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T t (srcLane3540 A P parity) p):=
   fun p hp ht=>rowZero3588 A P q b n T row t W _ _ ht hsKeep (hSrcZ p hp ht)
 have hbData:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T t (num M 1) (A.succ p)):=by
   intro p hp
   exact rowOne3588 A P q b n T original t W _ _ (le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hM)) hbKeep (hBase p hp)
 have hbL:=rowTwo3588 A P q b n T original t W (num M 1) A.zero (zero_le A C _) hbKeep hLeft
 have hbR:=rowTwo3588 A P q b n T original t W (num M 1) (A.succ m) hM hbKeep hRight
 have he:quotientEndRow3588 A P t m K r x=z:=quotientCost3596 A P row m K r x hDiv
 have hTime':leP A (quotientEndRow3588 A P t m K r x) T:=he.symm ▸ hTime
 have hDone:=actualQuotientRound3588 A P K x r q b n T t e W F j m ip h3 h4 (roundState3564 A P (A.succ j) 0) parity hTrace tab tail (hLive 1 (by decide)) (hLive 2 (by decide)) (hLive 3 (by decide)) (hLive 4 (by decide)) (hLive 5 (by decide)) hDiv hTime' hX hM hK hip hh3 hh4 hsData hsL hsR hsZ hbData hbL hbR hBlock
 rw [he] at hDone
 obtain ⟨hst,hI,hsH,hsZ',hbH,h3H,h4H,hbKeep',h3Keep',h4Keep',hdMarked,hdTail⟩:=hDone
 have hbAll:=rowCellsTrans3572 A P q b n T original t z W _ hbKeep hbKeep'
 have h3All:=rowCellsTrans3572 A P q b n T original t z W _ h3Keep h3Keep'
 have h4All:=rowCellsTrans3572 A P q b n T original t z W _ h4Keep h4Keep'
 cases parity <;> exact ⟨hst,hI,hdMarked,hdTail,hsH,hsZ',hbH,h3H,h4H,hbAll,h3All,h4All⟩
#print axioms actualRoundStep3596
end ATG.PAResearch.D3596
