import ShortLiteral3545
import FullRelease3537
import FrozenExit3538
namespace ATG.PAResearch.A3545
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3538 ATG.PAResearch.A3537 ATG.PAResearch.A3529 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C"=>core_of_literal_PA A P
local notation "M"=>actual_PA_words A P
local notation "N"=>num M
local notation "J"=>num M 2

-- Actual wrong complete token in the Full verifier: all prefix steps
-- read physical bits, reject moves neither read-only input nor candidate
-- head on the final bit. No host parse or rewind assumed.
include P in
theorem invalidRawToken3545(raw:List Bool)(s s1 s2 a0 a1 a2 tr:Nat)
 (hs:s<2202)(hs1:s1<2202)(hs2:s2<2202)
 (n T origin i ip h W F:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hi:ltP A (sc M (sc M i)) T)(hh:leP A h T)
 (hRaw:RawToken3442 A P n F ip a0 a1 a2)
 (hRead:pairAtI M W (cellAtI M (N 2202) (N 12) n T origin J h) (N tr))
 (hf:EchoFrame3426 A P (N 2202) (N 12) n T origin i W (N s) ip h)
 (hTable:StdToken3442 raw 2202 12 s s1 s2 228 a0 a1 a2 tr 1 1):
 EchoFrame3426 A P (N 2202) (N 12) n T origin (next3_3442 A P i) W (N 228) (sc M (sc M ip)) h:=by
 obtain ⟨hip,h0,h1,h2⟩:=hRaw
 exact tokenThree3442 A P raw 2202 12 s s1 s2 228 a0 a1 a2 tr 1 1 hs hs1 hs2 (by decide)
   n T origin i ip (sc M (sc M ip)) h h W F hTrace hi hh hip h0 h1 h2 hRead hf hTable
   (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))

-- A directly truncated raw token at its first bit-prefix. The actual
-- first bit has been consumed and the next input position is the right
-- marker; the actual partial-token state rejects on that marker.
include P in
theorem truncatedTokenOne3545(raw:List Bool)(s s1 a0 tr:Nat)(hs:s<2202)(hs1:s1<2202)
 (n T origin i ip h W F:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hPay:ltP A (sc M i) T)(hh:leP A h T)
 (hIp:sc M ip=sc M n)(hLeft:ltP A ip (sc M n))
 (hBit:inputSymbolI M n ip (N a0) F)
 (hRead:pairAtI M W (cellAtI M (N 2202) (N 12) n T origin J h) (N tr))
 (hf:EchoFrame3426 A P (N 2202) (N 12) n T origin i W (N s) ip h)
 (hStep:StdVerifyRow3410 raw 2202 12 s a0 tr s1 tr 1 2)
 (hReject:StdVerifyRow3410 raw 2202 12 s1 3 tr 228 tr 1 1):
 EchoFrame3426 A P (N 2202) (N 12) n T origin (sc M (sc M i)) W (N 228) (sc M n) h:=by
 have hi:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hPay)
 have hm:moveI M h h (N 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hMid:=echoStep3426 A P raw 2202 12 s a0 tr s1 1 2 hs (by omega)
   n T origin i ip (sc M ip) h h W F hTrace hi hh (lt_le A _ _ hLeft) hBit hRead hf hStep hm (inputRight3442 A P n ip hLeft)
 rw [hIp] at hMid
 have hSym:inputSymbolI M n (sc M n) (N 3) F:=Or.inr (Or.inl ⟨rfl,rfl⟩)
 have him:inputMoveI M (sc M n) (sc M n) (N 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 exact echoStep3426 A P raw 2202 12 s1 3 tr 228 1 1 hs1 (by decide)
   n T origin (sc M i) (sc M n) (sc M n) h h W F hTrace hPay hh (le_refl A C _) hSym hRead hMid hReject hm him

-- Any bad-token reset row is genuinely live. No global positive
-- terminal can already have occurred in that actual bounded history.
include P in
theorem resetNoEarlierYes3545(raw:List Bool)(n T origin r ip h W F:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hr:leP A r T)(hf:EchoFrame3426 A P (N 2202) (N 12) n T origin r W (N 228) ip h):
 ∀j,leP A j r→¬(M).bit (stateAtI M (N 2202) (N 12) n T j (N 2202)) W:=by
 intro j hj
 exact noEarlierYes3538 A P raw 2202 12 228 (by decide) n T j r W F hTrace hr hj hf.1

-- Actual Full outside state: all non-open complete tokens are malformed.
-- Literal row certificate is specific to the fixed interpreter-arm IDs.
def StdBadOutside3545(raw:List Bool):Prop:=
 ∀seen cap:Bool,∀a0 a1 a2:Nat,
 (a0=1∨a0=2)→(a1=1∨a1=2)→(a2=1∨a2=2)→¬(a0=1∧a1=1∧a2=1)→
 ∃s1 s2:Nat,s1<2202∧s2<2202∧StdToken3442 raw 2202 12 (fullOutside3537 seen cap) s1 s2 228 a0 a1 a2 2 1 1

include P in
theorem badOutsideToken3545(raw:List Bool)(seen cap:Bool)(a0 a1 a2:Nat)
 (n T origin i ip W F:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hRows:StdBadOutside3545 raw)(hi:ltP A (sc M (sc M i)) T)
 (h0:a0=1∨a0=2)(h1:a1=1∨a1=2)(h2:a2=1∨a2=2)(hBad:¬(a0=1∧a1=1∧a2=1))
 (hRaw:RawToken3442 A P n F ip a0 a1 a2)
 (hRead:pairAtI M W (cellAtI M (N 2202) (N 12) n T origin J A.zero) (N 2))
 (hf:EchoFrame3426 A P (N 2202) (N 12) n T origin i W (N (fullOutside3537 seen cap)) ip A.zero):
 EchoFrame3426 A P (N 2202) (N 12) n T origin (next3_3442 A P i) W (N 228) (sc M (sc M ip)) A.zero:=by
 obtain ⟨s1,s2,hs1,hs2,hTable⟩:=hRows seen cap a0 a1 a2 h0 h1 h2 hBad
 have hs:fullOutside3537 seen cap<2202:=by cases seen <;> cases cap <;> decide
 exact invalidRawToken3545 A P raw (fullOutside3537 seen cap) s1 s2 a0 a1 a2 2 hs hs1 hs2 n T origin i ip A.zero W F hTrace hi (zero_le A C _) hRaw hRead hf hTable

-- The first token of arbitrary physical raw input is invalid when it
-- is present but not OPEN. This theorem does not assume RawHead or
-- GlobalRawGrammar, and starts from the actual unsealed returned frame.
include P in
theorem fullBadFirstToken3545(raw:List Bool)(a0 a1 a2:Nat)(F n w width T i ip W:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hSeal:StdRunSeal3529 raw)(hInput:StdInputRun3529 raw 2202 12)(hEcho:StdCandidateWidth3402 raw 2202 12 1197)
 (hRows:StdBadOutside3545 raw)
 (hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hTape:ReturnedTape3529 A P (N 2202) (N 12) n T i W w width)
 (hSt:(M).bit (stateAtI M (N 2202) (N 12) n T i (N 1191)) W)
 (hIn:(M).bit (inputAtI M (N 2202) (N 12) n T i ip) W)
 (hHead:(M).bit (headAtI M (N 2202) (N 12) n T i J (sc M width)) W)
 (hPay:leP A (next3_3442 A P (RunEntryTime3529 A P i width ip)) T)
 (h0:a0=1∨a0=2)(h1:a1=1∨a1=2)(h2:a2=1∨a2=2)(hBad:¬(a0=1∧a1=1∧a2=1))
 (hRaw:RawToken3442 A P n F (M).one a0 a1 a2):
 ∃r,leP A r T∧EchoFrame3426 A P (N 2202) (N 12) n T (sc M i) r W (N 228) (sc M (sc M (M).one)) A.zero∧
 (∀j,leP A j r→¬(M).bit (stateAtI M (N 2202) (N 12) n T j (N 2202)) W):=by
 let start:=RunEntryTime3529 A P i width ip
 have hEntry:leP A start T:=le_trans A C _ _ _ (next3Le3442 A P _) hPay
 obtain ⟨hSealed,hFrame⟩:=returnedVerifierEntry3529 A P raw n T i ip W F w width hTrace hSeal hInput hEcho hEntry hWidth hip hTape hSt hIn hHead
 have hTime:ltP A (sc M (sc M start)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) hPay
 have hf:=badOutsideToken3545 A P raw false false a0 a1 a2 n T (sc M i) start (M).one W F hTrace hRows hTime h0 h1 h2 hBad hRaw hSealed.1 hFrame
 exact ⟨next3_3442 A P start,hPay,hf,resetNoEarlierYes3545 A P raw n T _ _ _ _ W F hTrace hPay hf⟩

include P in
theorem truncatedTokenTwo3545(raw:List Bool)(s s1 s2 a0 a1 tr:Nat)(hs:s<2202)(hs1:s1<2202)(hs2:s2<2202)
 (n T origin i ip h W F:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hPay:ltP A (sc M (sc M i)) T)(hh:leP A h T)
 (hIp:sc M (sc M ip)=sc M n)(hLeft0:ltP A ip (sc M n))(hLeft1:ltP A (sc M ip) (sc M n))
 (hBit0:inputSymbolI M n ip (N a0) F)(hBit1:inputSymbolI M n (sc M ip) (N a1) F)
 (hRead:pairAtI M W (cellAtI M (N 2202) (N 12) n T origin J h) (N tr))
 (hf:EchoFrame3426 A P (N 2202) (N 12) n T origin i W (N s) ip h)
 (hStep0:StdVerifyRow3410 raw 2202 12 s a0 tr s1 tr 1 2)
 (hStep1:StdVerifyRow3410 raw 2202 12 s1 a1 tr s2 tr 1 2)
 (hReject:StdVerifyRow3410 raw 2202 12 s2 3 tr 228 tr 1 1):
 EchoFrame3426 A P (N 2202) (N 12) n T origin (next3_3442 A P i) W (N 228) (sc M n) h:=by
 have hi:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (le_trans A C _ _ _ (scLe3442 A P _) (lt_le A _ _ hPay))
 have hm:moveI M h h (N 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hMid:=echoStep3426 A P raw 2202 12 s a0 tr s1 1 2 hs (by omega)
   n T origin i ip (sc M ip) h h W F hTrace hi hh (lt_le A _ _ hLeft0) hBit0 hRead hf hStep0 hm (inputRight3442 A P n ip hLeft0)
 exact truncatedTokenOne3545 A P raw s1 s2 a1 tr hs1 hs2 n T origin (sc M i) (sc M ip) h W F hTrace hPay hh hIp hLeft1 hBit1 hRead hMid hStep1 hReject

-- Every physical payload position below the actual right boundary
-- supplies exactly one of the two binary input symbols, never marker3.
include P in
theorem payloadInput3545(n p F:A.α)(hp:ltP A p n):
 ∃a:Nat,(a=1∨a=2)∧inputSymbolI M n (sc M p) (N a) F:=by
 classical
 by_cases hb:(M).bit p F
 · exact ⟨2,Or.inr rfl,Or.inr (Or.inr ⟨p,lt_le A _ _ hp,(strictPA3085 A P _ _).mpr hp,rfl,Or.inr ⟨hb,rfl⟩⟩)⟩
 · exact ⟨1,Or.inl rfl,Or.inr (Or.inr ⟨p,lt_le A _ _ hp,(strictPA3085 A P _ _).mpr hp,rfl,Or.inl ⟨hb,(oneNum3370 A P).symm⟩⟩)⟩

def StdTruncatedInitial3545(raw:List Bool):Prop:=
 (∀a0:Nat,(a0=1∨a0=2)→∃s1:Nat,s1<2202∧StdVerifyRow3410 raw 2202 12 1199 a0 2 s1 2 1 2∧StdVerifyRow3410 raw 2202 12 s1 3 2 228 2 1 1)∧
 (∀a0 a1:Nat,(a0=1∨a0=2)→(a1=1∨a1=2)→∃s1 s2:Nat,s1<2202∧s2<2202∧
  StdVerifyRow3410 raw 2202 12 1199 a0 2 s1 2 1 2∧StdVerifyRow3410 raw 2202 12 s1 a1 2 s2 2 1 2∧StdVerifyRow3410 raw 2202 12 s2 3 2 228 2 1 1)

include P in
theorem truncatedInitial3545(raw:List Bool)(n T origin i W F:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hRows:StdTruncatedInitial3545 raw)(hPay:ltP A (sc M (sc M i)) T)
 (hN:n=(M).one∨n=sc M (M).one)
 (hRead:pairAtI M W (cellAtI M (N 2202) (N 12) n T origin J A.zero) (N 2))
 (hf:EchoFrame3426 A P (N 2202) (N 12) n T origin i W (N 1199) (M).one A.zero):
 ∃r,leP A r (next3_3442 A P i)∧EchoFrame3426 A P (N 2202) (N 12) n T origin r W (N 228) (sc M n) A.zero:=by
 have hOne:(M).one=sc M A.zero:=by rw [scEq3005 A P];rfl
 have hOnePos:ltP A A.zero (M).one:=by rw [hOne,scEq3005 A P];exact succ_pos A C _
 have hp0:ltP A A.zero n:=by
   rcases hN with he|he
   · rw [he];exact hOnePos
   · rw [he,scEq3005 A P];exact succ_pos A C _
 obtain ⟨a0,ha0,hBit0⟩:=payloadInput3545 A P n A.zero F hp0
 rw [←hOne] at hBit0
 rcases hN with he|he
 · obtain ⟨s1,hs1,hStep,hReject⟩:=hRows.1 a0 ha0
   have hLeft:ltP A (M).one (sc M n):=by rw [he,scEq3005 A P];exact lt_self_succ A C _
   have hp:ltP A (sc M i) T:=lt_le_trans A C _ _ _ (scLt3442 A P _) (lt_le A _ _ hPay)
   exact ⟨sc M (sc M i),scLe3442 A P _,truncatedTokenOne3545 A P raw 1199 s1 a0 2 (by decide) hs1 n T origin i (M).one A.zero W F
      hTrace hp (zero_le A C _) (by rw [he]) hLeft hBit0 hRead hf hStep hReject⟩
 · have hp1:ltP A (M).one n:=by rw [he,scEq3005 A P];exact lt_self_succ A C _
   obtain ⟨a1,ha1,hBit1⟩:=payloadInput3545 A P n (M).one F hp1
   obtain ⟨s1,s2,hs1,hs2,hStep0,hStep1,hReject⟩:=hRows.2 a0 a1 ha0 ha1
   have hLeft1:ltP A (sc M (M).one) (sc M n):=by rw [he,scEq3005 A P (sc M (M).one)];exact lt_self_succ A C _
   have hLeft0:ltP A (M).one (sc M n):=lt_le_trans A C _ _ _ hp1 (scLe3442 A P _)
   exact ⟨next3_3442 A P i,le_refl A C _,truncatedTokenTwo3545 A P raw 1199 s1 s2 a0 a1 2 (by decide) hs1 hs2 n T origin i (M).one A.zero W F
      hTrace hPay (zero_le A C _) (by rw [he]) hLeft0 hLeft1 hBit0 hBit1 hRead hf hStep0 hStep1 hReject⟩

-- From actual unsealed returned output, both possible initial truncated
-- input lengths execute the literal partial-token right-marker rejection.
include P in
theorem fullTruncatedInitial3545(raw:List Bool)(F n w width T i ip W:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hSeal:StdRunSeal3529 raw)(hInput:StdInputRun3529 raw 2202 12)(hEcho:StdCandidateWidth3402 raw 2202 12 1197)
 (hRows:StdTruncatedInitial3545 raw)(hN:n=(M).one∨n=sc M (M).one)
 (hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hTape:ReturnedTape3529 A P (N 2202) (N 12) n T i W w width)
 (hSt:(M).bit (stateAtI M (N 2202) (N 12) n T i (N 1191)) W)
 (hIn:(M).bit (inputAtI M (N 2202) (N 12) n T i ip) W)
 (hHead:(M).bit (headAtI M (N 2202) (N 12) n T i J (sc M width)) W)
 (hPay:leP A (next3_3442 A P (RunEntryTime3529 A P i width ip)) T):
 ∃r,leP A r (next3_3442 A P (RunEntryTime3529 A P i width ip))∧
 EchoFrame3426 A P (N 2202) (N 12) n T (sc M i) r W (N 228) (sc M n) A.zero∧
 (∀j,leP A j r→¬(M).bit (stateAtI M (N 2202) (N 12) n T j (N 2202)) W):=by
 let start:=RunEntryTime3529 A P i width ip
 have hEntry:leP A start T:=le_trans A C _ _ _ (next3Le3442 A P _) hPay
 obtain ⟨hSealed,hFrame⟩:=returnedVerifierEntry3529 A P raw n T i ip W F w width hTrace hSeal hInput hEcho hEntry hWidth hip hTape hSt hIn hHead
 have hTime:ltP A (sc M (sc M start)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) hPay
 obtain ⟨r,hr,hf⟩:=truncatedInitial3545 A P raw n T (sc M i) start W F hTrace hRows hTime hN hSealed.1 hFrame
 exact ⟨r,hr,hf,resetNoEarlierYes3545 A P raw n T _ _ _ _ W F hTrace (le_trans A C _ _ _ hr hPay) hf⟩

#print axioms invalidRawToken3545
#print axioms truncatedTokenOne3545
#print axioms resetNoEarlierYes3545
#print axioms badOutsideToken3545
#print axioms fullBadFirstToken3545
#print axioms truncatedTokenTwo3545
#print axioms payloadInput3545
#print axioms truncatedInitial3545
#print axioms fullTruncatedInitial3545
end ATG.PAResearch.A3545
