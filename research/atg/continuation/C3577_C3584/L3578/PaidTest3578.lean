import OrdinalCoverage3578
import CompleteTest3522
import PaidFlag3530


namespace ATG.PAResearch.L3522
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3402
open ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434
open ATG.PAResearch.L3458 ATG.PAResearch.L3474 ATG.PAResearch.L3490
open ATG.PAResearch.L3514 ATG.PAResearch.L3554 ATG.PAResearch.L3442
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem sealEntryCoverage3578(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i ip W:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) (A.mul (num M 3) m) T T (embedWord2973 A raw) W F)
 (hWidth:leP A (sc M width) T)(hip:leP A ip (sc M (A.mul (num M 3) m)))
 (hTape:WitnessTape3434 A P (num M q) (num M b) (A.mul (num M 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (num M q) (num M b) (A.mul (num M 3) m) T origin i W (num M 14) ip (sc M width))
 (hBudget:leP A (A.succ (A.add (testEntry3522 A i width ip) (A.mul (num M 10) m))) T)
 (hq:22<q)(hOutside:outside false false=20)
 (hSeal:StdSealAny3522 raw q b)(hRewind:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
:
 leP A i (testEntry3522 A i width ip)∧
 (∀t,leP A i t→ltP A t (testEntry3522 A i width ip)→
   StateIn3514 A P (num M q) (num M b) (A.mul (num M 3) m) T t W [14,16,18])∧
 EchoFrame3426 A P (num M q) (num M b) (A.mul (num M 3) m) T origin (testEntry3522 A i width ip) W
   (num M (outside false false)) (tokenIp3458 A P A.zero) A.zero:=by
 let n:=A.mul (num M 3) m
 let mid:=A.add (sc M i) width
 let start:=sc M mid
 let entry:=testEntry3522 A i width ip
 have hEntry:entry=sc M (A.add start ip):=by
  simp only [entry,testEntry3522,start,mid,scEq3005 A P]
 have hEntryBound:leP A entry T:=le_trans A C _ _ _ (add_ge_left A entry (A.mul (num M 10) m))
  (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget)
 have hEnd2:ltP A (A.add start ip) T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _)
  (hEntry ▸ hEntryBound)
 have hEnd1:ltP A mid T:=lt_le_trans A C _ _ _ (show ltP A mid start from by change ltP A mid (sc M mid);rw [scEq3005 A P];exact lt_self_succ A C _)
  (le_trans A C _ _ _ (add_ge_left A start ip) (lt_le A _ _ hEnd2))
 have hS:=sealAny3522 A P raw q b (by omega) n T i origin ip W F w width hTrace hEnd1 hWidth hip hTape hBase hSeal
 have hR:=rewindEcho3522 A P raw q b (by omega) n T origin start W F ip hTrace hRewind hEcho hip hEnd2 hTape.1 hS
 have hToken:tokenIp3458 A P A.zero=(M).one:=by
  unfold tokenIp3458
  rw [scEq3005 A P,(C).mul0]
  exact (oneNum3370 A P).trans (numSucc2973 A P 0) |>.symm
 rw [←hEntry,←hOutside,←hToken] at hR

 have hi:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P]; exact lt_self_succ A C _)
   (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hEnd1))
 have hLen:leP A width T:=le_trans A C _ _ _ (by rw [scEq3005 A P]; exact lt_le A _ _ (lt_self_succ A C _)) hWidth
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hNext:=echoStep3426 A P raw q b 14 a 2 16 0 1 (by omega) (by omega)
   n T origin i ip ip (sc M width) width W F hTrace hi hWidth hip hSym hTape.2.1 hBase (hSeal.1 a ha)
   (Or.inl ⟨rfl,Or.inr rfl⟩) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
 have hPayload:∀p,ltP A p width→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (sc M p)) (num M tr):=by
   intro p hp
   obtain ⟨tr,htr,hr,_⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ p hTape hp
   exact ⟨tr,htr,hr⟩
 have hRBase:RewindCore3522 A P A.zero n (num M q) (num M b) T start W ip:=by
   refine ⟨ip,zero_add A C _,?_⟩
   rw [(C).add0]
   have hc:=hS.2.2.2 A.zero (zero_le A C _)
   exact ⟨hS.1,hS.2.1,hS.2.2.1,pairTwoBits3410 A P _ _ ((pairTransport3245 A P W W _ _ _ hc.1 hc.2).mp hTape.1)⟩
 have hOrder:leP A i entry:=by
   rw [hEntry]
   exact le_trans A C _ _ _ (scLe3442 A P i) (le_trans A C _ _ _ (add_ge_left A _ _)
    (le_trans A C _ _ _ (scLe3442 A P mid) (le_trans A C _ _ _ (add_ge_left A _ _) (scLe3442 A P _))))
 refine ⟨hOrder,?_,hR⟩
 intro t hlo hhi
 rcases (le_lt_or_eq A C _ _).mp hlo with hlt|he
 · have hLo:leP A (sc M i) t:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hlt
   by_cases hEarly:leP A t mid
   · exact ⟨16,by simp,rewindRange3546 A P raw q b 16 18 (by omega) width n T (sc M i) origin W F ip t
       hTrace hSeal.2 (lt_le A _ _ hEnd1) hLen hip hLo hEarly hPayload hNext⟩
   · have hlt':ltP A mid t:=by by_contra hn;exact hEarly (not_lt_le A C _ _ hn)
     have hStart:leP A start t:=by unfold start;rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hlt'
     have hTop:leP A t (A.add start ip):=by change ltP A t entry at hhi; rw [hEntry,scEq3005 A P] at hhi;exact (lt_succ_le A C _ _).mp hhi
     obtain ⟨k,hk⟩:=hStart
     subst t
     obtain ⟨d,hd⟩:=hTop
     rw [add_assoc A C] at hd
     have hk':leP A k ip:=⟨d,add_cancel_left A C _ _ _ hd⟩
     obtain ⟨p,_,hSt,_,_,_⟩:=rewindAllAt3522 A P raw q b (by omega) n T start W F k ip hTrace hRewind hip (lt_le A _ _ hEnd2) hk' hRBase
     exact ⟨18,by simp,hSt⟩
 · subst t;exact ⟨14,by simp,hBase.1⟩
#print axioms sealEntryCoverage3578
end ATG.PAResearch.L3522

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem completeTestEnvelope3578(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m w width T i ip W fh total remain:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hShort:ShortMachineCovered3570 raw q b inside states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hWidth:leP A (sc M width) T)(hip:leP A ip (sc M (A.mul (N 3) m)))
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T i W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T i i W (N 14) ip (sc M width))
 (hBudget:leP A (A.succ (A.add (testEntry3522 A i width ip) (A.mul (N 10) m))) T)
 (h22:22<q)(hOutside:outside false false=20)
 (hSeal:StdSealAny3522 raw q b)(hRewind:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1)
 (hNo:22∉states)(hQuiet:TestQuietCert3538 raw q b states)
 (hQuietSeal0:∀s∈[14,16,18],StdQuietTape3538 raw q b s 0 true)
 (hQuietSeal3:∀s∈[14,16,18],StdQuietTape3538 raw q b s 3 true)
 (hQuietSeal4:∀s∈[14,16,18],StdQuietTape3538 raw q b s 4 true)
 (hf:leP A fh T)(hp:leP A (sc M total) T)(hm:leP A (sc M (A.mul (N 3) m)) T)
 (hFlag:FlagZero3530 A P (N q) (N b) (A.mul (N 3) m) T i W fh)
 (hWH:(M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T i (N 3) width) W)
 (hCH:(M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T i (N 4) (sc M total)) W)
 (hBlank:BlankTail3514 A P (N q) (N b) (A.mul (N 3) m) T i W width)
 (hMeasure:Measured3394 A P (N q) (N b) (A.mul (N 3) m) T i (A.mul (N 3) m) W)
 (hCap:CapTape3522 A P (N q) (N b) (A.mul (N 3) m) T i W total remain):
 ∃r ip',∃yes:Bool,leP A i r∧leP A r (A.succ (A.add (testEntry3522 A i width ip) (A.mul (N 10) m)))∧
 (yes=true↔GlobalRawVerifier M F w m)∧
 (∀t,leP A i t→ltP A t r→¬StateIn3514 A P (N q) (N b) (A.mul (N 3) m) T t W [22,q])∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T i r W (N (if yes then q else 22)) ip' (if yes then A.zero else (M).one)∧
 FlagZero3530 A P (N q) (N b) (A.mul (N 3) m) T r W fh∧
 WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T r W w width∧
 BlankTail3514 A P (N q) (N b) (A.mul (N 3) m) T r W width∧
 (M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T r (N 3) width) W∧
 Measured3394 A P (N q) (N b) (A.mul (N 3) m) T r (A.mul (N 3) m) W∧
 (M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T r (N 4) (sc M total)) W∧
 CapTape3522 A P (N q) (N b) (A.mul (N 3) m) T r W total remain:=by
 let n:=A.mul (N 3) m
 let entry:=testEntry3522 A i width ip
 obtain ⟨hOrd,hCover,hEntry⟩:=sealEntryCoverage3578 A P raw q b inside outside F m w width T i i ip W hTrace hWidth hip hTape hBase hBudget h22 hOutside hSeal hRewind hEcho
 have hEntryBound:leP A entry T:=le_trans A C _ _ _ (add_ge_left A entry (A.mul (N 10) m))
    (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget)
 have hLiveSeal:∀s:Nat,s∈[14,16,18]→s<q:=by
   intro s hs;simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
   rcases hs with rfl|rfl|rfl <;> omega
 obtain ⟨hF',hCH',hCap'⟩:=controlByCoverage3578 A P raw q b [14,16,18] n T i entry W F fh total remain hTrace hEntryBound hOrd hf hp
   hCover hLiveSeal hQuietSeal0 hQuietSeal4 hFlag hCH hCap
 have hw:leP A width T:=le_trans A C _ _ _ (scLe3442 A P _) hWidth
 have hQ3:=quietByCoverage3578 A P raw q b 3 (by decide) [14,16,18] n T i entry W F width hTrace hEntryBound hOrd hw hCover hLiveSeal hQuietSeal3 hWH
 obtain ⟨hW',hB'⟩:=quietCandidate3538 A P _ _ _ _ _ _ _ _ _ hEntry.2.2.2 hWidth hTape hBlank
 have hM':Measured3394 A P (N q) (N b) n T entry n W:=measuredTransport3514 A P _ _ _ _ _ _ _ hm hQ3.1 hMeasure
 obtain ⟨r,ip',yes,hlo,hr,hYes,hEarlier,hFrame⟩:=legalFirstCandidate3570 A P raw q b inside outside states F m w width T i entry W hNon hF hFM hGrammar hW hWM
   hTrace hMachine hInner hClose hShort hOpenStates hWidth hTape hEntry hBudget h22 hQuiet.1 hNo hFinal
 have hBound:leP A r T:=le_trans A C _ _ _ hr hBudget
 have hExit:StateIn3514 A P (N q) (N b) n T r W [22,q]:=by
   cases yes
   · exact ⟨22,by simp,hFrame.1⟩
   · exact ⟨q,by simp,hFrame.1⟩
 have hIn:StateIn3514 A P (N q) (N b) n T entry W states:=⟨outside false false,(hOpenStates false false).1,hEntry.1⟩
 obtain ⟨hFlagR,hTapeR,hBlankR,hWHR,hMR,hCHR,hCapR⟩:=orderedExitSemantic3570 A P raw q b states n T entry r W F fh A.zero w width total remain
   hTrace hBound hlo hf (zero_le A C _) hWidth hp hm hIn hExit hEarlier hF' (hQ3.2 rfl) hCH' hW' hB' hM' hCap' hQuiet
 refine ⟨r,ip',yes,le_trans A C _ _ _ hOrd hlo,hr,hYes,?_,hFrame,hFlagR,hTapeR,hBlankR,hWHR,hMR,hCHR,hCapR⟩
 intro t hL hH
 by_cases ht:ltP A t entry
 · have hT:leP A t T:=le_trans A C _ _ _ (lt_le A _ _ ht) hEntryBound
   exact coveredNoExit3554 A P raw q b [14,16,18] h22 hLiveSeal (by decide) n T t W F hTrace hT (hCover t hL ht)
 · exact hEarlier t (not_lt_le A C _ _ ht) hH
#print axioms completeTestEnvelope3578
end ATG.PAResearch.L3554


namespace ATG.PAResearch.L3530
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3522
open ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 0

include P in
theorem paidCapCoverage3578(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T start W F ip total pred L:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add (pivotRow3530 A start L) L) T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hLen:A.add L (A.succ pred)=total)
 (hTape:CapTape3522 A P (num M q) (num M b) n T start W total (A.succ pred))
 (hBase:CapEcho3522 A P (num M q) (num M b) n T start start W (num M 8) ip (sc M total))
 (hTable:StdCapConsume3522 raw q b):
 ∀t,leP A start t→ltP A t (paidRow3530 A start L)→
   StateIn3514 A P (num M q) (num M b) n T t W [8,10,12]:=by
 have hCap:=paidCap3530 A P raw q b hq n T start W F ip total pred L hTrace hEnd hip hSize hLen hTape hBase hTable
 have hPivotBound:leP A (pivotRow3530 A start L) T:=le_trans A C _ _ _
  (add_ge_left A (pivotRow3530 A start L) L) (lt_le A _ _ hEnd)
 have hSeekBound:leP A (seekRow3530 A start L) T:=le_trans A C _ _ _
  (lt_le A _ _ (lt_self_succ A C _)) hPivotBound
 have hi:ltP A start T:=lt_le_trans A C _ _ _ (lt_self_succ A C _)
  (le_trans A C _ _ _ (add_ge_left A (A.succ start) L) hSeekBound)

 intro t hlo hhi
 rcases (le_lt_or_eq A C _ _).mp hlo with hlt|he
 · have hStart:leP A (A.succ start) t:=(succ_le_lt A C _ _).mpr hlt
   by_cases hSeek:leP A t (seekRow3530 A start L)
   · obtain ⟨k,hk⟩:=hStart
     subst t
     obtain ⟨d,hd⟩:=hSeek
     unfold seekRow3530 at hd
     rw [add_assoc A C] at hd
     have hk':leP A k L:=⟨d,add_cancel_left A C _ _ _ hd⟩
     obtain ⟨p,_,hf⟩:=capPrefixLeft3530 A P raw q b hq n T start W F ip total (A.succ pred) L k hTrace
       (by simpa only [scEq3005 A P,seekRow3530] using hSeekBound) hip hSize hLen hTape hBase hTable hk'
     exact ⟨10,by simp,by simpa only [scEq3005 A P] using hf.1⟩
   · have hAfter:ltP A (seekRow3530 A start L) t:=by by_contra hn;exact hSeek (not_lt_le A C _ _ hn)
     have hP:leP A (pivotRow3530 A start L) t:=(succ_le_lt A C _ _).mpr hAfter
     have hEnd':leP A t (A.add (pivotRow3530 A start L) L):=(lt_succ_le A C _ _).mp hhi
     obtain ⟨k,hk⟩:=hP
     subst t
     obtain ⟨d,hd⟩:=hEnd'
     rw [add_assoc A C] at hd
     have hk':leP A k L:=⟨d,add_cancel_left A C _ _ _ hd⟩
     obtain ⟨p,_,hf⟩:=capPrefixRight3530 A P raw q b hq n T (pivotRow3530 A start L) W F ip total pred L k hTrace
       (lt_le A _ _ hEnd) hip hSize hLen hCap.2.2.2.1 hCap.2.2.1 hTable hk'
     exact ⟨12,by simp,hf.1⟩
 · subst t;exact ⟨8,by simp,hBase.1⟩
#print axioms paidCapCoverage3578
end ATG.PAResearch.L3530

namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
include P in
theorem paidTestEnvelope3578(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)(states:List Nat)
 (F m w width T i ip W fh total pred L:A.α)(hNon:m≠A.zero)
 (hF:(M).length F=sc M (A.mul (N 3) m))(hFM:(M).bit (A.mul (N 3) m) F)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hW:(M).length w=sc M width)(hWM:(M).bit width w)
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hInner:CoveredClauseMachine3554 raw q b inside states)
 (hClose:ClauseCloseCovered3554 raw q b inside (outside true) states)
 (hShort:ShortMachineCovered3570 raw q b inside states)
 (hOpenStates:∀seen cap,outside seen cap∈states∧hMachine.open1 seen cap∈states∧hMachine.open2 seen cap∈states)
 (hWidth:leP A (sc M width) T)(hip:leP A ip (sc M (A.mul (N 3) m)))
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T i W w width)
 (hCHead:(M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T i (N 2) (sc M width)) W)
 (hBase:CapEcho3522 A P (N q) (N b) (A.mul (N 3) m) T i i W (N 8) ip (sc M total))
 (hCapEnd:ltP A (A.add (pivotRow3530 A i L) L) T)(hLen:A.add L (A.succ pred)=total)
 (hCapTable:StdCapConsume3522 raw q b)(hOther:StdCapOther3530 raw q b)
 (hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10)(hFlag12:StdFlagQuiet3530 raw q b 12)
 (hBudget:leP A (A.succ (A.add (testEntry3522 A (paidRow3530 A i L) width ip) (A.mul (N 10) m))) T)
 (h22:22<q)(hOutside:outside false false=20)
 (hSeal:StdSealAny3522 raw q b)(hRewind:StdInputRewind3410 raw q b)(hEcho:StdCandidateWidth3402 raw q b 18)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1)
 (hNo:22∉states)(hQuiet:TestQuietCert3538 raw q b states)
 (hQuietSeal0:∀s∈[14,16,18],StdQuietTape3538 raw q b s 0 true)
 (hQuietSeal3:∀s∈[14,16,18],StdQuietTape3538 raw q b s 3 true)
 (hQuietSeal4:∀s∈[14,16,18],StdQuietTape3538 raw q b s 4 true)
 (hf:leP A fh T)(hp:leP A (sc M total) T)(hm:leP A (sc M (A.mul (N 3) m)) T)
 (hFlag:FlagZero3530 A P (N q) (N b) (A.mul (N 3) m) T i W fh)
 (hWH:(M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T i (N 3) width) W)
 (hCH:(M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T i (N 4) (sc M total)) W)
 (hBlank:BlankTail3514 A P (N q) (N b) (A.mul (N 3) m) T i W width)
 (hMeasure:Measured3394 A P (N q) (N b) (A.mul (N 3) m) T i (A.mul (N 3) m) W)
 (hCap:CapTape3522 A P (N q) (N b) (A.mul (N 3) m) T i W total (A.succ pred)):
 ∃r ip',∃yes:Bool,leP A i r∧leP A r (A.succ (A.add (testEntry3522 A (paidRow3530 A i L) width ip) (A.mul (N 10) m)))∧
 (yes=true↔GlobalRawVerifier M F w m)∧
 (∀t,leP A i t→ltP A t r→¬StateIn3514 A P (N q) (N b) (A.mul (N 3) m) T t W [22,q])∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T (paidRow3530 A i L) r W (N (if yes then q else 22)) ip' (if yes then A.zero else (M).one)∧
 FlagZero3530 A P (N q) (N b) (A.mul (N 3) m) T r W fh∧
 WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T r W w width∧
 BlankTail3514 A P (N q) (N b) (A.mul (N 3) m) T r W width∧
 (M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T r (N 3) width) W∧
 Measured3394 A P (N q) (N b) (A.mul (N 3) m) T r (A.mul (N 3) m) W∧
 (M).bit (headAtI M (N q) (N b) (A.mul (N 3) m) T r (N 4) (sc M total)) W∧
 CapTape3522 A P (N q) (N b) (A.mul (N 3) m) T r W total pred:=by
 let n:=A.mul (N 3) m
 let sealRow:=paidRow3530 A i L
 have hw:leP A width T:=le_trans A C _ _ _ (by rw [scEq3005 A P]; exact lt_le A _ _ (lt_self_succ A C _)) hWidth
 have hPaid:=paidCap3530 A P raw q b (by omega) n T i W F ip total pred L
   hTrace hCapEnd hip hp hLen hCap hBase hCapTable
 have hOther':=paidOther3530 A P raw q b (by omega) n T i W F ip total pred L (sc M width) width
   hTrace hCapEnd hip hp hWidth hw hLen hCap hBase hCHead hWH hCapTable hOther
 have hFlag':=paidFlag3530 A P raw q b (by omega) n T i W F ip total pred L fh
   hTrace hCapEnd hip hp hf hLen hCap hBase hFlag hCapTable hFlag8 hFlag10 hFlag12
 obtain ⟨hTape',hBlank'⟩:=quietCandidate3538 A P _ _ _ _ _ _ _ _ _ hOther'.1.2 hWidth hTape hBlank
 have hMeasure':=measuredTransport3514 A P _ _ _ _ _ _ _ hm hOther'.2.2 hMeasure
 have hSealFrame:EchoFrame3426 A P (N q) (N b) n T sealRow sealRow W (N 14) ip (sc M width):=
   ⟨hPaid.2.2.2.2.1.1,hPaid.2.2.2.2.1.2.1,hOther'.1.1,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
 obtain ⟨r,ip',yes,hlo,hr,hYes,hEarlier,hFrame,hFlagR,hTapeR,hBlankR,hWHR,hMR,hCHR,hCapR⟩:=
   completeTestEnvelope3578 A P raw q b inside outside states F m w width T sealRow ip W fh total pred hNon hF hFM hGrammar hW hWM
    hTrace hMachine hInner hClose hShort hOpenStates hWidth hip hTape' hSealFrame hBudget h22 hOutside hSeal hRewind hEcho hFinal
    hNo hQuiet hQuietSeal0 hQuietSeal3 hQuietSeal4 hf hp hm hFlag' hOther'.2.1 hPaid.2.2.2.2.1.2.2.1 hBlank' hMeasure' hPaid.2.2.2.2.2
 have hOrd:leP A i sealRow:=by unfold sealRow;rw [paidRowExact3530 A P];exact add_ge_left A _ _
 have hCapCov:=paidCapCoverage3578 A P raw q b (by omega) n T i W F ip total pred L hTrace hCapEnd hip hp hLen hCap hBase hCapTable
 have hCapLive:∀s:Nat,s∈[8,10,12]→s<q:=by
   intro s hs;simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
   rcases hs with rfl|rfl|rfl <;> omega
 refine ⟨r,ip',yes,le_trans A C _ _ _ hOrd hlo,hr,hYes,?_,hFrame,hFlagR,hTapeR,hBlankR,hWHR,hMR,hCHR,hCapR⟩
 intro t hL hH
 by_cases ht:ltP A t sealRow
 · have hSealBound:leP A sealRow T:=by unfold sealRow paidRow3530;exact (succ_le_lt A C _ _).mpr hCapEnd
   have hT:leP A t T:=le_trans A C _ _ _ (lt_le A _ _ ht) hSealBound
   exact coveredNoExit3554 A P raw q b [8,10,12] h22 hCapLive (by decide) n T t W F hTrace hT (hCapCov t hL ht)
 · exact hEarlier t (not_lt_le A C _ _ ht) hH
#print axioms paidTestEnvelope3578
end ATG.PAResearch.L3554
