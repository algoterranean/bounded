import OuterFinal3474
import PartialSchedule3482
namespace ATG.PAResearch.L3482
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- Execute exactly the good preceding literals, not the later out-of-range
-- suffix; the beta source roster only describes grammar, not states.
include P in
theorem partialLiteralFrame3482(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(initialCap:Bool)
 (g:GrammarRoster3458 A)(F m start L sourceWidth w width T origin i W K:A.α)
 (hRoster:GrammarRosterGood3458 A P g F m start L sourceWidth)
 (hK:leP A K g.count)(hRange:∀k,ltP A k K→ltP A (name3458 A P g k) width)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:ClauseMachine3450 raw q b inside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (inside false initialCap)) (tokenIp3458 A P (A.succ start)) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 4) L)) T):
 ∃hit cap:Bool,EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin
   (A.add i (A.mul (N 4) (offset3458 A P g K))) W (N (inside hit cap))
   (tokenIp3458 A P (A.add start (A.succ (offset3458 A P g K)))) A.zero:=by
 obtain ⟨plan,hCount,hr0,hip0,hNames,hPol,hRows,hIps,hSchedule⟩:=partialSchedule3482 A P g F m start L sourceWidth width i T K hRoster hK hRange hBudget
 have hBase':EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin (row3450 A P plan A.zero) W (N (inside false initialCap)) (ip3450 A P plan A.zero) A.zero:=by
   rw [hr0,hip0];exact hBase
 obtain ⟨hit,cap,_,_,hf⟩:=generatedClauseAll3450 A P raw q b inside initialCap plan (A.mul (N 3) m) T origin W F w width hTrace hMachine hSchedule hWidth hTape hBase'
   K (by rw [hCount];exact le_refl A C _)
 rw [hRows _ (le_refl A C _),hIps _ (le_refl A C _)] at hf
 exact ⟨hit,cap,hf⟩

theorem shortCost3482(r width:A.α):
 sc M (A.add (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P r)) width)) width)=
 A.add r (A.add (A.mul (N 4) width) (N 10)):=by
 simp only [scAdd3458 A P,next3Add3458 A P,tripleAt3434]
 rw [show N 4=A.add (N 3) (N 1) from numAdd2973 A P 3 1,add_mul A C]
 have hOne:A.mul (N 1) width=width:=by rw [mul_comm A C,numSucc2973 A P 0];exact mul_one A C _
 rw [hOne]
 letI : Std.Associative A.add := ⟨add_assoc A C⟩
 letI : Std.Commutative A.add := ⟨add_comm A C⟩
 calc
   _ = A.add r (A.add (A.add (A.mul (N 3) width) width) (A.add (A.add (N 3) (N 3)) (A.add (N 3) (N 1)))):=by ac_rfl
   _ = _ :=by rw [←numAdd2973 A P,←numAdd2973 A P,←numAdd2973 A P]

include P in
theorem shortPrefixBudget3482(g:GrammarRoster3458 A)(F m start L sourceWidth i width K T:A.α)
 (hRoster:GrammarRosterGood3458 A P g F m start L sourceWidth)
 (hK:ltP A K g.count)(hBad:leP A width (name3458 A P g K))
 (hBudget:leP A (A.add i (A.mul (N 4) L)) T):
 let r:=A.add i (A.mul (N 4) (offset3458 A P g K))
 ltP A (A.add (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P r)) width)) width) T:=by
 intro r
 apply (succ_le_lt A C _ _).mp
 rw [←scEq3005 A P,shortCost3482 A P]
 have hcost:leP A (A.add (A.mul (N 4) width) (N 10)) (A.mul (N 4) (A.add (name3458 A P g K) (N 3))):=by
   rw [mul_add A C,←numMul3458 A P]
   have h10:leP A (N 10) (N 12):=numMono2965 A P 10 12 (by decide)
   apply le_trans A C _ _ _ (add_mono_left A C _ _ (A.mul (N 4) width) h10)
   rw [add_comm A C (A.mul (N 4) width) (N 12),add_comm A C (A.mul (N 4) (name3458 A P g K)) (N 12)]
   exact add_mono_left A C _ _ _ (mul_mono_left A C _ _ (N 4) hBad)
 apply le_trans A C _ _ _ (add_mono_left A C _ _ r hcost)
 unfold r
 rw [add_assoc A C,←mul_add A C,←hRoster.advances K hK]
 exact le_trans A C _ _ _ (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 4) (hRoster.bounded _ ((succ_le_lt A C _ _).mpr hK)))) hBudget

#print axioms partialLiteralFrame3482
#print axioms shortCost3482
#print axioms shortPrefixBudget3482
end ATG.PAResearch.L3482
