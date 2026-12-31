import ShortLiteral3490
import GrammarTokens3458
import SignStart3442
namespace ATG.PAResearch.A3545
open ATG.PAResearch.L3490 ATG.PAResearch.L3482
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
noncomputable local instance shortDecEq3545 : DecidableEq A.α := Classical.decEq _

include P in
theorem shortLiteral3545(raw:List Bool)(q b inside sign1 sign2 first f1 f2 stroke s1 s2 sg:Nat)
 (n T origin i ip W F w width v:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hPrelude:StdSignPrelude3442 raw q b inside sign1 sign2 first f1 f2 stroke sg)
 (hs1:s1<q)(hs2:s2<q)(h228:228<q)
 (hStroke:StdStrokeRepeat3434 raw q b stroke s1 s2)
 (hReject:∀x:Nat,x=1∨x=2→StdToken3442 raw q b stroke s1 s2 228 2 1 x 2 1 1)
 (hV:leP A width v)(hWidth:leP A (sc M width) T)
 (hRawSign:RawToken3442 A P n F ip 1 2 (if sg=1 then 1 else 2))
 (hRawFirst:RawToken3442 A P n F (next3_3442 A P ip) 2 1 1)
 (hRawStroke:RawStrokeRun3434 A P n (next3_3442 A P (next3_3442 A P ip)) F v)
 (hRawStop:RawToken3442 A P n F (tripleAt3434 A P (next3_3442 A P (next3_3442 A P ip)) width) 2 1 (if width=v then 2 else 1))
 (hTape:WitnessTape3434 A P (N q) (N b) n T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) n T origin i W (N inside) ip A.zero)
 (hBudget:ltP A (A.add (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) width)) width) T):
 EchoFrame3426 A P (N q) (N b) n T origin
   (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) width)) W
   (N 228) (sc M (sc M (tripleAt3434 A P (next3_3442 A P (next3_3442 A P ip)) width))) (sc M width):=by
 let start:=next3_3442 A P (next3_3442 A P i)
 let qip:=next3_3442 A P (next3_3442 A P ip)
 let er:=tripleAt3434 A P start width
 let ei:=tripleAt3434 A P qip width
 have hEndB:leP A er T:=le_trans A C _ _ _ (next3Le3442 A P er)
   (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hBudget))
 have hStart:leP A start er:=add_ge_left A _ _
 have hTime:ltP A (sc M (sc M (next3_3442 A P i))) T:=
   lt_le_trans A C _ _ _ (next3Lt3442 A P _) (le_trans A C _ _ _ hStart hEndB)
 have hPreludeFrame:=signPrelude3442 A P raw q b inside sign1 sign2 first f1 f2 stroke sg n T origin i ip W F
   hTrace hPrelude hTime hRawSign hRawFirst hTape.1 hBase
 have hInput:leP A ei (sc M n):=le_trans A C _ _ _ (scLe3442 A P ei)
   (le_trans A C _ _ _ (scLe3442 A P _) (lt_le A _ _ hRawStop.1))
 have hHead(k:A.α):A.add (M).one k=sc M k:=by
   rw [add_comm A C];rfl
 have hHeadB:leP A (A.add (M).one width) T:=by rw [hHead];exact hWidth
 have hPayload(j:A.α)(hj:ltP A j width):∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (N q) (N b) n T origin (N 2) (sc M j)) (N tr):=by
   obtain ⟨tr,htr,hread,_⟩:=witnessRead3434 A P (N q) (N b) n T origin W w width j hTape hj
   exact ⟨tr,htr,hread⟩
 have hPayload'(j:A.α)(hj:ltP A j width):∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (N q) (N b) n T origin (N 2) (A.add (M).one j)) (N tr):=by
   rw [hHead];exact hPayload j hj
 have hStrokeFrame:=strokeAll3434 A P raw q b stroke s1 s2 hPrelude.strokeLive hs1 hs2 width n T start origin W F qip (M).one width
   hTrace hStroke (le_refl A C _) hEndB hInput hHeadB (fun k hk=>hRawStroke k (lt_le_trans A C _ _ _ hk hV)) hPayload' hPreludeFrame
 change EchoFrame3426 A P (N q) (N b) n T origin er W (N stroke) ei (A.add (M).one width) at hStrokeFrame
 rw [hHead] at hStrokeFrame
 have hStopTime:ltP A (sc M (sc M er)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P er)
   (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hBudget))
 obtain ⟨hh,ha0,ha1,ha2⟩:=hRawStop
 have hX:(if width=v then 2 else 1:Nat)=1∨(if width=v then 2 else 1:Nat)=2:=by split <;> simp
 exact tokenThree3442 A P raw q b stroke s1 s2 228 2 1 (if width=v then 2 else 1) 2 1 1
   hPrelude.strokeLive hs1 hs2 (by omega) n T origin er ei (sc M (sc M ei)) (sc M width) (sc M width) W F
   hTrace hStopTime hWidth hh ha0 ha1 ha2 hTape.2.1 hStrokeFrame (hReject _ hX)
   (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))

#print axioms shortLiteral3545
end ATG.PAResearch.A3545
