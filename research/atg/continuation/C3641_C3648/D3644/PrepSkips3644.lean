import PrepStart3636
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

include P in
theorem seedSkip3644(q b n T e W F original i S D value mv old4 new4 ip:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:PrepTable3636 A P q b e W S D value none (M).one mv)
 (hq:ltP A S q)(hi:ltP A i T)(hOne:leP A (sc M A.zero) T)(h4:leP A old4 T)(hip:leP A ip (sc M n))
 (hc:pairAtI M W (cellAtI M q b n T i (num M 4) old4) value)(hMove:moveI M old4 new4 mv)
 (hSeed:CopySeed3636 A P q b n T original i W S old4 ip):
 CopySeed3636 A P q b n T original (sc M i) W D new4 ip:=by
 obtain ⟨hs,hI,hh0,hTwo,hZero,hh4,hCells,hQuiet⟩:=hSeed
 obtain ⟨hs',hI',hh0',hc0,⟨new,_,hh4',hm⟩,hc4,hQ⟩:=actualPrepSkip3636 A P q b n T e W F i S D value mv (sc M A.zero) old4 ip hTrace hTable hq hi hOne h4 hip hs hI hh0 hh4 hc hQuiet
 have he:=moveUnique3269 A P old4 new new4 mv hm hMove
 subst new
 exact ⟨hs',hI',hh0',rowTwo3588 A P q b n T i (sc M i) W (num M 0) A.zero (zero_le A C _) hc0 hTwo,
   fun p hp ht=>rowZero3588 A P q b n T i (sc M i) W (num M 0) p ht hc0 (hZero p hp ht),
   hh4',rowCellsTrans3572 A P q b n T original i (sc M i) W (num M 4) hCells hc4,hQ⟩

-- For s>=2 the two skips move from s to s-2, preserving all scratch and stage data.
include P in
theorem actualPrepSkips3644(q b n T e W F original i x ip:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTab1:PrepTable3636 A P q b e W (prepState3636 A P 1) (prepState3636 A P 2) (M).one none (M).one A.zero)
 (hTab2:PrepTable3636 A P q b e W (prepState3636 A P 2) (prepState3636 A P 3) (M).one none (M).one A.zero)
 (hq1:ltP A (prepState3636 A P 1) q)(hq2:ltP A (prepState3636 A P 2) q)
 (hi:ltP A (sc M i) T)(hSize:leP A (A.succ (A.succ (A.succ x))) T)(hip:leP A ip (sc M n))
 (hStage:MarkedEchoFrame3564 A P q b n T original W (A.succ (A.succ x)) (sc M (A.succ (A.succ x))) 4)
 (hSeed:CopySeed3636 A P q b n T original i W (prepState3636 A P 1) (A.succ (A.succ x)) ip):
 CopySeed3636 A P q b n T original (sc M (sc M i)) W (prepState3636 A P 3) x ip:=by
 have hi0:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi)
 have h4:leP A (A.succ (A.succ x)) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hSize
 have h4':leP A (A.succ x) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) h4
 have hOne:leP A (sc M A.zero) T:=by
   rw [scEq3005 A P];exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr (zero_le A C x))) h4'
 have hCell1:=rowOne3588 A P q b n T original i W (num M 4) (A.succ (A.succ x)) h4 hSeed.2.2.2.2.2.2.1 (hStage.2.1 (A.succ x) (lt_self_succ A C _))
 have hS1:=seedSkip3644 A P q b n T e W F original i (prepState3636 A P 1) (prepState3636 A P 2) (M).one A.zero (A.succ (A.succ x)) (A.succ x) ip hTrace hTab1 hq1 hi0 hOne h4 hip ((onePair3540 A P _ _).mpr hCell1) (Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩) hSeed
 have hCell2:=rowOne3588 A P q b n T original (sc M i) W (num M 4) (A.succ x) h4' hS1.2.2.2.2.2.2.1 (hStage.2.1 x (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _)))
 exact seedSkip3644 A P q b n T e W F original (sc M i) (prepState3636 A P 2) (prepState3636 A P 3) (M).one A.zero (A.succ x) x ip hTrace hTab2 hq2 hi hOne h4' hip ((onePair3540 A P _ _).mpr hCell2) (Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩) hS1

-- For s=1 the first skip reaches the origin and the second stays on marker2.
include P in
theorem actualPrepSkipsOne3644(q b n T e W F original i ip:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTab1:PrepTable3636 A P q b e W (prepState3636 A P 1) (prepState3636 A P 2) (M).one none (M).one A.zero)
 (hTab2:PrepTable3636 A P q b e W (prepState3636 A P 2) (prepState3636 A P 3) (num M 2) none (M).one (M).one)
 (hq1:ltP A (prepState3636 A P 1) q)(hq2:ltP A (prepState3636 A P 2) q)
 (hi:ltP A (sc M i) T)(hSize:leP A (A.succ (A.succ A.zero)) T)(hip:leP A ip (sc M n))
 (hStage:MarkedEchoFrame3564 A P q b n T original W (A.succ A.zero) (sc M (A.succ A.zero)) 4)
 (hSeed:CopySeed3636 A P q b n T original i W (prepState3636 A P 1) (A.succ A.zero) ip):
 CopySeed3636 A P q b n T original (sc M (sc M i)) W (prepState3636 A P 3) A.zero ip:=by
 have hi0:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi)
 have h4:leP A (A.succ A.zero) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hSize
 have hOne:leP A (sc M A.zero) T:=by rw [scEq3005 A P];exact h4
 have hCell1:=rowOne3588 A P q b n T original i W (num M 4) (A.succ A.zero) h4 hSeed.2.2.2.2.2.2.1 (hStage.2.1 A.zero (lt_self_succ A C _))
 have hS1:=seedSkip3644 A P q b n T e W F original i (prepState3636 A P 1) (prepState3636 A P 2) (M).one A.zero (A.succ A.zero) A.zero ip hTrace hTab1 hq1 hi0 hOne h4 hip ((onePair3540 A P _ _).mpr hCell1) (Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩) hSeed
 have hCell2:=rowTwo3588 A P q b n T original (sc M i) W (num M 4) A.zero (zero_le A C _) hS1.2.2.2.2.2.2.1 hStage.2.2.1
 exact seedSkip3644 A P q b n T e W F original (sc M i) (prepState3636 A P 2) (prepState3636 A P 3) (num M 2) (M).one A.zero A.zero ip hTrace hTab2 hq2 hi hOne (zero_le A C _) hip (Or.inr (Or.inr ⟨rfl,hCell2.1,hCell2.2⟩)) (Or.inr (Or.inl ⟨rfl,rfl⟩)) hS1
#print axioms seedSkip3644
#print axioms actualPrepSkips3644
#print axioms actualPrepSkipsOne3644
end ATG.PAResearch.D3604
