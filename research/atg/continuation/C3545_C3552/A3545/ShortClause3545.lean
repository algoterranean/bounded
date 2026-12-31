import ShortLiteral3545
import PartialClause3482
namespace ATG.PAResearch.A3545
open ATG.PAResearch.L3490 ATG.PAResearch.L3482
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
noncomputable local instance clauseDecEq3545 : DecidableEq A.α := Classical.decEq _

-- Exact fixed exterior row family for the too-short candidate path.
def ShortMachine3545(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat):Prop:=
 ∀hit cap pos:Bool,∃sign1 sign2 first f1 f2 stroke s1 s2:Nat,
 StdSignPrelude3442 raw q b (inside hit cap) sign1 sign2 first f1 f2 stroke (if pos then 1 else 0)∧
 s1<q∧s2<q∧
 StdStrokeRepeat3434 raw q b stroke s1 s2∧
 (∀x:Nat,x=1∨x=2→StdToken3442 raw q b stroke s1 s2 228 2 1 x 2 1 1)

include P in
theorem shortClause3545(raw:List Bool)(q b:Nat)(inside:Bool→Bool→Nat)(initialCap:Bool)
 (g:GrammarRoster3458 A)(F m start L sourceWidth w width T origin i W K:A.α)
 (hRoster:GrammarRosterGood3458 A P g F m start L sourceWidth)
 (hK:ltP A K g.count)(hRange:∀k,ltP A k K→ltP A (name3458 A P g k) width)
 (hBad:leP A width (name3458 A P g K))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:ClauseMachine3450 raw q b inside)(hShort:ShortMachine3545 raw q b inside)(h228:228<q)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (inside false initialCap)) (tokenIp3458 A P (A.succ start)) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 4) L)) T):
 ∃r ip,leP A r (A.add i (A.mul (N 4) L))∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N 228) ip (sc M width):=by
 classical
 let d:=offset3458 A P g K
 let v:=name3458 A P g K
 let pol:=pol3458 A P g K
 let pos:Bool:=if pol=(M).one then true else false
 let r:=A.add i (A.mul (N 4) d)
 let ip:=tokenIp3458 A P (A.add start (A.succ d))
 obtain ⟨hit,cap,hFrame⟩:=partialLiteralFrame3482 A P raw q b inside initialCap g F m start L sourceWidth w width T origin i W K
   hRoster (lt_le A _ _ hK) hRange hTrace hMachine hWidth hTape hBase hBudget
 obtain ⟨sign1,sign2,first,f1,f2,stroke,s1,s2,hPrelude,hs1,hs2,hStroke,hReject⟩:=hShort hit cap pos
 obtain ⟨hSign,hFirst,hSt,hEnd⟩:=literalRaw3458 A P F m start L (A.succ d) v pol (hRoster.literals K hK)
 have hSign':RawToken3442 A P (A.mul (N 3) m) F ip 1 2 (if (if pos then 1 else 0:Nat)=1 then 1 else 2):=by
   by_cases hp:pol=(M).one <;> simp [pos,hp,ip] at hSign ⊢ <;> exact hSign
 have hStop:=shortStopRaw3490 A P F m start L (A.succ d) v pol width (hRoster.literals K hK) hBad
 have hPay:=shortPrefixBudget3482 A P g F m start L sourceWidth i width K T hRoster hK hBad hBudget
 have hf:=shortLiteral3545 A P raw q b (inside hit cap) sign1 sign2 first f1 f2 stroke s1 s2 (if pos then 1 else 0)
   (A.mul (N 3) m) T origin r ip W F w width v hTrace hPrelude hs1 hs2 h228 hStroke hReject hBad hWidth hSign' hFirst hSt hStop hTape hFrame hPay
 refine ⟨_,_,?_,hf⟩
 let early:=next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P r)) width)
 have hEarlier:leP A early (sc M (A.add early width)):=le_trans A C _ _ _ (add_ge_left A _ _) (scLe3442 A P _)
 apply le_trans A C _ _ _ hEarlier
 unfold early
 rw [shortCost3482 A P]
 have hcost:leP A (A.add (A.mul (N 4) width) (N 10)) (A.mul (N 4) (A.add v (N 3))):=by
   rw [mul_add A C,←numMul3458 A P]
   have h10:leP A (N 10) (N 12):=numMono2965 A P 10 12 (by decide)
   apply le_trans A C _ _ _ (add_mono_left A C _ _ (A.mul (N 4) width) h10)
   rw [add_comm A C (A.mul (N 4) width) (N 12),add_comm A C (A.mul (N 4) v) (N 12)]
   exact add_mono_left A C _ _ _ (mul_mono_left A C _ _ (N 4) hBad)
 apply le_trans A C _ _ _ (add_mono_left A C _ _ r hcost)
 unfold r d v
 rw [add_assoc A C,←mul_add A C,←hRoster.advances K hK]
 exact add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 4) (hRoster.bounded _ ((succ_le_lt A C _ _).mpr hK)))

#print axioms shortClause3545
end ATG.PAResearch.A3545
