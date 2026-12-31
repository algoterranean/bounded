import LiteralCoverage3474
import OuterOwner3474
import LeastFormula3490
import ActualClause3474
import Token3442
import StrokePhase3434
namespace ATG.PAResearch.L3474
open ATG.PAResearch.L3458 ATG.PAResearch.L3466
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem actualClauseOrdered3546(raw:List Bool)(q b s0 s1 s2:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat)(initialCap:Bool)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hs3:inside false initialCap≤q+1)
    (F m start L w width T origin i W:A.α)
    (hNameBound:∀j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) j a p→ltP A a width)
    (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L))
    (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
    (hMachine:ClauseMachine3450 raw q b inside)(hClose:ClauseCloseCert3450 raw q b inside outside)
    (hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
    (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N s0) (tokenIp3458 A P start) A.zero)
    (hOpen:StdToken3442 raw q b s0 s1 s2 (inside false initialCap) 1 1 1 2 1 2)
    (hBudget:leP A (next3_3442 A P (A.add (next3_3442 A P i) (A.mul (N 4) L))) T):
    ∃r ip:A.α,∃hit cap:Bool,
      (hit=true↔RawHitI M (RawWindowCode M (GlobalRawCode M F m) start L) (fun j=>(M).bit j w))∧
      (cap=true↔initialCap=true∨∃j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) j a p∧A.succ a=width)∧
      leP A i r∧leP A r (A.add i (A.add (A.mul (N 4) L) (N 6)))∧
      (hit=true→ip=tokenIp3458 A P (A.add start L))∧
      EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N (if hit then outside cap else 22)) ip (if hit then A.zero else (M).one):=by
  obtain ⟨g,hRoster⟩:=rosterExists3466 A P F m start L width hGrammar hNameBound
  let startRow:=next3_3442 A P i
  let T0:=A.add startRow (A.mul (N 4) L)
  let n:=A.mul (N 3) m
  have hT0:leP A T0 T:=le_trans A C _ _ _ (next3Le3442 A P _) hBudget
  have hStart:leP A startRow T0:=add_ge_left A _ _
  obtain ⟨plan,hCount,hr0,hip0,hNames,hPol,hRows,hIps,hRaw,hCloseRaw⟩:=affineSchedule3474 A P g F m start L width startRow T0 hRoster (le_refl A C _)
  have hLast:leP A (row3450 A P plan plan.count) T0:=lastRowBudget3458 A P plan n T0 F width hRaw (hr0 ▸ hStart)
  have hPay3:leP A (next3_3442 A P (row3450 A P plan plan.count)) T:=by
    apply le_trans A C _ _ _ _ hBudget
    rw [next3Add3458 A P,next3Add3458 A P,add_comm A C (row3450 A P plan plan.count) (N 3),add_comm A C T0 (N 3)]
    exact add_mono_left A C _ _ _ hLast
  have hCloseTime:ltP A (sc M (sc M (row3450 A P plan plan.count))) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) hPay3
  have hOpenTime:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) (le_trans A C _ _ _ hStart hT0)
  obtain ⟨ep,hEnd,hOpenCode,_,_⟩:=hGrammar.2
  have hCode:GlobalRawCode M F m start (nv M 0):=by
    have hx:=hOpenCode.2
    change GlobalRawCode M F m (A.add start A.zero) _ at hx
    rw [(C).add0] at hx;exact hx
  have hOpenRaw:=rawToken3458 A P F m start 0 hCode
  have hFirstIp:ip3450 A P plan A.zero=next3_3442 A P (tokenIp3458 A P start):=hip0.trans (tokenIpNext3458 A P start)
  obtain ⟨hit,cap,hH,hC,hFrame⟩:=openCompleteClause3450 A P raw q b s0 s1 s2 inside outside initialCap hs0 hs1 hs2 hs3 plan
    n T origin i (tokenIp3458 A P start) W F w width hTrace hMachine (rawScheduleBudget3458 A P plan n T0 T F width hRaw hT0)
    hClose hWidth hTape hBase hOpenTime hOpenRaw hOpen hr0 hFirstIp hCloseTime hCloseRaw
  let r:=next3_3442 A P (row3450 A P plan plan.count)
  let ip:=if hit then next3_3442 A P (ip3450 A P plan plan.count) else sc M (sc M (ip3450 A P plan plan.count))
  have hPC:(∃j,ltP A j plan.count∧litTruth3450 A P plan w j)↔RosterHit3466 A P g w g.count:=by
    rw [hCount];unfold RosterHit3466
    apply exists_congr;intro j
    constructor
    · rintro ⟨hj,hv⟩;exact ⟨hj,(planRosterTruth3466 A P g plan w j (hNames j hj) (hPol j hj)).mp hv⟩
    · rintro ⟨hj,hv⟩;exact ⟨hj,(planRosterTruth3466 A P g plan w j (hNames j hj) (hPol j hj)).mpr hv⟩
  have hCC:(∃j,ltP A j plan.count∧A.succ (var3450 A P plan j)=width)↔
      (∃j,ltP A j g.count∧A.succ (name3458 A P g j)=width):=by
    rw [hCount]
    apply exists_congr;intro j
    constructor
    · rintro ⟨hj,h⟩;exact ⟨hj,hNames j hj ▸ h⟩
    · rintro ⟨hj,h⟩;exact ⟨hj,(hNames j hj).symm ▸ h⟩
  refine ⟨r,ip,hit,cap,hH.trans (hPC.trans (rosterRawHit3466 A P g w F m start L width hRoster hGrammar).symm),
    hC.trans (or_congr Iff.rfl (hCC.trans (rosterCap3464 A P g F m start L width hRoster hGrammar))),?_,?_,?_,hFrame⟩
  · unfold r
    apply le_trans A C _ _ _ (next3Le3442 A P i)
    apply le_trans A C _ _ _ _ (next3Le3442 A P _)
    rw [hRows _ (by rw [hCount];exact le_refl A C _)]
    exact add_ge_left A _ _
  · have hr:leP A r (next3_3442 A P T0):=by
      unfold r
      rw [next3Add3458 A P,next3Add3458 A P,add_comm A C (row3450 A P plan plan.count) (N 3),add_comm A C T0 (N 3)]
      exact add_mono_left A C _ _ _ hLast
    have hEq:next3_3442 A P T0=A.add i (A.add (A.mul (N 4) L) (N 6)):=by
      unfold T0 startRow
      rw [next3Add3458 A P,next3Add3458 A P]
      letI : Std.Associative A.add := ⟨add_assoc A C⟩
      letI : Std.Commutative A.add := ⟨add_comm A C⟩
      calc
        _ = A.add i (A.add (A.mul (N 4) L) (A.add (N 3) (N 3))):=by ac_rfl
        _ = _ :=by rw [←numAdd2973 A P]
    exact hEq ▸ hr
  · intro hh
    simp only [ip,hh,if_true]
    rw [hIps _ (by rw [hCount];exact le_refl A C _),hCount]
    have hEndCursor:=closeUnique3466 A P F m start L _ ep hGrammar hEnd hRoster.close
    rw [hEndCursor,←tokenIpNext3458 A P,←(C).addS,←show suc M ep=A.succ ep from scEq3005 A P ep]
    rw [hEnd]
#print axioms actualClauseOrdered3546
end ATG.PAResearch.L3474
namespace ATG.PAResearch.L3546
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3490
open Arithmetic (feval beta)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
def crossD3546:DFormula := .ex (dand (dbeta (.var 2) (.var 3) (.var 1) (.var 0)) (dlt (.var 4) (.var 0)))
def crossEnv3546(A:Arithmetic.{0})(a b t:A.α):A.Env := fun i => if i=0 then a else if i=1 then b else t
theorem crossExact3546(a b t k:A.α):
  feval E (Arithmetic.push k (crossEnv3546 A a b t)) crossD3546 ↔ ltP A t (beta E a b k) := by
  unfold crossD3546
  change (∃d,feval E (Arithmetic.push d (Arithmetic.push k (crossEnv3546 A a b t))) (dand _ _)) ↔ _
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dlt_eval E H]
  change (∃d,d=beta E a b k∧ltP A t d)↔_
  constructor
  · rintro ⟨d,rfl,h⟩;exact h
  · intro h;exact ⟨_,rfl,h⟩
include P in
theorem crossPaidBoundary3546(a b t K:A.α)
    (hStart:leP A (beta E a b A.zero) t)(hEnd:ltP A t (beta E a b K)):
    ∃j,ltP A j K∧leP A (beta E a b j) t∧ltP A t (beta E a b (A.succ j)) := by
  obtain ⟨k,hK,hk,hPre⟩:=leastFormula3490 A P crossD3546 (crossEnv3546 A a b t) K ((crossExact3546 A P a b t K).mpr hEnd)
  have hCross:ltP A t (beta E a b k):=(crossExact3546 A P a b t k).mp hk
  have hn:k≠A.zero:=by intro he;rw [he] at hCross;exact lt_not_le A C _ _ hCross hStart
  have hPos:ltP A A.zero k:=(strictPA3085 A P _ _).mp ⟨zero_le A C _,Ne.symm hn⟩
  obtain ⟨j,hj⟩:=hPos
  rw [zero_add A C] at hj
  subst k
  refine ⟨j,(succ_le_lt A C _ _).mp hK,?_,hCross⟩
  apply not_lt_le A C
  intro h
  exact hPre j (lt_self_succ A C _) ((crossExact3546 A P a b t j).mpr h)
#print axioms crossExact3546
#print axioms crossPaidBoundary3546
end ATG.PAResearch.L3546
namespace ATG.PAResearch.L3442
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem tokenThreeCovered3546(raw:List Bool)(q b s0 s1 s2 s3 a0 a1 a2 tr mv im:Nat)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hs3:s3≤q+1)
    (n T origin i ip ip' h h' W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M (sc M i)) T)(ho:leP A h T)
    (hp:ltP A (sc M (sc M ip)) (sc M n))
    (ha0:inputSymbolI M n ip (num M a0) F)
    (ha1:inputSymbolI M n (sc M ip) (num M a1) F)
    (ha2:inputSymbolI M n (sc M (sc M ip)) (num M a2) F)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J h) (num M tr))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s0) ip h)
    (hTable:StdToken3442 raw q b s0 s1 s2 s3 a0 a1 a2 tr mv im)
    (hMove:moveI M h h' (num M mv))(hIM:inputMoveI M (sc M (sc M ip)) ip' (num M im) (sc M n)):
    (M).bit (stateAtI M (num M q) (num M b) n T i (num M s0)) W∧
    (M).bit (stateAtI M (num M q) (num M b) n T (sc M i) (num M s1)) W∧
    (M).bit (stateAtI M (num M q) (num M b) n T (sc M (sc M i)) (num M s2)) W∧
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (sc M (sc M i))) W (num M s3) ip' h':=by
  have hp1:ltP A (sc M ip) (sc M n):=lt_trans A C _ _ _ (scLt3442 A P _) hp
  have hp0:ltP A ip (sc M n):=lt_trans A C _ _ _ (scLt3442 A P _) hp1
  have hi1:ltP A (sc M i) T:=lt_trans A C _ _ _ (scLt3442 A P _) hi
  have hi0:ltP A i T:=lt_trans A C _ _ _ (scLt3442 A P _) hi1
  have hmStay:moveI M h h (num M 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
  have h1:=echoStep3426 A P raw q b s0 a0 tr s1 1 2 hs0 (by omega) n T origin i ip (sc M ip) h h W F hTrace hi0 ho (lt_le A _ _ hp0) ha0 hRead hFrame hTable.1 hmStay (inputRight3442 A P n ip hp0)
  have h2:=echoStep3426 A P raw q b s1 a1 tr s2 1 2 hs1 (by omega) n T origin (sc M i) (sc M ip) (sc M (sc M ip)) h h W F hTrace hi1 ho (lt_le A _ _ hp1) ha1 hRead h1 hTable.2.1 hmStay (inputRight3442 A P n _ hp1)
  refine ⟨hFrame.1,h1.1,h2.1,?_⟩
  exact echoStep3426 A P raw q b s2 a2 tr s3 mv im hs2 hs3 n T origin (sc M (sc M i)) (sc M (sc M ip)) ip' h h' W F hTrace hi ho (lt_le A _ _ hp) ha2 hRead h2 hTable.2.2 hMove hIM

#print axioms tokenThreeCovered3546
end ATG.PAResearch.L3442
namespace ATG.PAResearch.L3434
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

open ATG.PAResearch.L3442
include P in
theorem strokeCovered3546(raw:List Bool)(q b s s1 s2:Nat)
    (hs:s<q)(hs1:s1<q)(hs2:s2<q)
    (k L n T start origin W F ip h:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdStrokeRepeat3434 raw q b s s1 s2)
    (hk:ltP A k L)(hEnd:leP A (tripleAt3434 A P start L) T)
    (hInputEnd:leP A (tripleAt3434 A P ip L) (sc M n))(hHeadEnd:leP A (A.add h L) T)
    (hRaw:RawStrokeRun3434 A P n ip F L)
    (hPayload:∀j,ltP A j L→∃tr:Nat,tr≤1∧pairAtI M W
       (cellAtI M (num M q) (num M b) n T origin J (A.add h j)) (num M tr))
    (hPrev:StrokeCore3434 A P k (num M q) (num M b) n T start origin W (num M s) ip h):
    ((M).bit (stateAtI M (num M q) (num M b) n T (tripleAt3434 A P start k) (num M s)) W)∧
    ((M).bit (stateAtI M (num M q) (num M b) n T (sc M (tripleAt3434 A P start k)) (num M s1)) W)∧
    ((M).bit (stateAtI M (num M q) (num M b) n T (sc M (sc M (tripleAt3434 A P start k))) (num M s2)) W):=by
  have hk':leP A (A.succ k) L:=(succ_le_lt A C _ _).mpr hk
  have hTime3:leP A (tripleAt3434 A P start (A.succ k)) T:=
    le_trans A C _ _ _ (tripleMono3434 A P start _ _ hk') hEnd
  have hIp3:leP A (tripleAt3434 A P ip (A.succ k)) (sc M n):=
    le_trans A C _ _ _ (tripleMono3434 A P ip _ _ hk') hInputEnd
  rw [tripleSucc3434 A P,scEq3005 A P (sc M (sc M (tripleAt3434 A P start k)))] at hTime3
  rw [tripleSucc3434 A P,scEq3005 A P (sc M (sc M (tripleAt3434 A P ip k)))] at hIp3
  have hTime:ltP A (sc M (sc M (tripleAt3434 A P start k))) T:=(succ_le_lt A C _ _).mp hTime3
  have hIP:ltP A (sc M (sc M (tripleAt3434 A P ip k))) (sc M n):=(succ_le_lt A C _ _).mp hIp3
  have hh:leP A (A.add h k) T:=le_trans A C _ _ _
    (add_mono_left A C _ _ h (lt_le A _ _ hk)) hHeadEnd
  obtain ⟨tr,ht,hReadOrig⟩:=hPayload k hk
  obtain ⟨hSt,hIn,hHead,hKeep⟩:=hPrev
  have hRead:= (pairTransport3245 A P W W _ _ _ (hKeep _ hh).1 (hKeep _ hh).2).mp hReadOrig
  obtain ⟨ha0,ha1,ha2⟩:=hRaw k hk
  have hTable':StdToken3442 raw q b s s1 s2 s 2 1 1 tr 2 2:=hTable tr ht
  have hResult:=tokenThreeCovered3546 A P raw q b s s1 s2 s 2 1 1 tr 2 2 hs hs1 hs2 (by omega)
    n T origin (tripleAt3434 A P start k) (tripleAt3434 A P ip k) (sc M (sc M (sc M (tripleAt3434 A P ip k))))
    (A.add h k) (sc M (A.add h k)) W F hTrace hTime hh hIP ha0 ha1 ha2 hReadOrig ⟨hSt,hIn,hHead,hKeep⟩ hTable'
    (Or.inr (Or.inr ⟨rfl,rfl⟩)) (inputRight3442 A P n _ hIP)
  exact ⟨hResult.1,hResult.2.1,hResult.2.2.1⟩
#print axioms strokeCovered3546
end ATG.PAResearch.L3434
