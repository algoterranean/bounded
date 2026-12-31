import MalformedLocal3545
import GrammarTokens3458
namespace ATG.PAResearch.A3553
open ATG.PAResearch.A3545 ATG.PAResearch.A3537 ATG.PAResearch.L3458
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C"=>core_of_literal_PA A P
local notation "M"=>actual_PA_words A P
local notation "N"=>num M
local notation "J"=>num M 2

-- Actual Full verifier's only four raw-token boundary modes.
-- Boolean parameters are the literal BFS state flags, not guessed rows.
inductive RawMode3553 where
 | outside (seen cap:Bool)
 | inside (hit cap:Bool)
 | first (sg hit cap:Bool)
 | stroke (sg hit cap:Bool)

def rawModeState3553:RawMode3553→Nat
 | .outside seen cap=>fullOutside3537 seen cap
 | .inside hit cap=>fullInside3537 hit cap
 | .first sg hit cap=>if hit then (if cap then (if sg then 1301 else 1302) else (if sg then 1298 else 1299)) else
    (if cap then (if sg then 1295 else 1296) else (if sg then 1223 else 1224))
 | .stroke sg hit cap=>if hit then (if cap then (if sg then 1359 else 1360) else (if sg then 1357 else 1358)) else
    (if cap then (if sg then 1355 else 1356) else (if sg then 1242 else 1243))

def validCode3553:RawMode3553→Nat→Prop
 | .outside _ _,t=>t=0
 | .inside _ _,t=>t=1∨t=2∨t=3
 | .first _ _ _,t=>t=4
 | .stroke _ _ _,t=>t=4∨t=5

def mustRejectRight3553:RawMode3553→Prop
 | .outside _ _=>False
 | _=>True

theorem modeBound3553(md:RawMode3553):rawModeState3553 md<2202:=by
 cases md with
 | outside seen cap=>cases seen <;> cases cap <;> decide
 | inside hit cap=>cases hit <;> cases cap <;> decide
 | first sg hit cap=>cases sg <;> cases hit <;> cases cap <;> decide
 | stroke sg hit cap=>cases sg <;> cases hit <;> cases cap <;> decide

def bitSymbol3553 (x:Nat):Prop:=x=1∨x=2
def tokenCode3553(a0 a1 a2:Nat):Nat:=4*(a0-1)+2*(a1-1)+(a2-1)

-- All of these are literal row facts on the fixed standard Full code.
-- No transition property is inferred from source grammar or from tests.
def StdMalformedModes3553(raw:List Bool):Prop:=
 (∀md:RawMode3553,∀a0 a1 a2 tr:Nat,
  bitSymbol3553 a0→bitSymbol3553 a1→bitSymbol3553 a2→tr≤2→
  ¬validCode3553 md (tokenCode3553 a0 a1 a2)→
  ∃s1 s2:Nat,s1<2202∧s2<2202∧StdToken3442 raw 2202 12 (rawModeState3553 md) s1 s2 228 a0 a1 a2 tr 1 1)∧
 (∀md:RawMode3553,∀tr:Nat,tr≤2→mustRejectRight3553 md→StdVerifyRow3410 raw 2202 12 (rawModeState3553 md) 3 tr 228 tr 1 1)∧
 (∀md:RawMode3553,∀a0 tr:Nat,bitSymbol3553 a0→tr≤2→
   ∃s1:Nat,s1<2202∧StdVerifyRow3410 raw 2202 12 (rawModeState3553 md) a0 tr s1 tr 1 2∧
    StdVerifyRow3410 raw 2202 12 s1 3 tr 228 tr 1 1)∧
 (∀md:RawMode3553,∀a0 a1 tr:Nat,bitSymbol3553 a0→bitSymbol3553 a1→tr≤2→
   ∃s1 s2:Nat,s1<2202∧s2<2202∧StdVerifyRow3410 raw 2202 12 (rawModeState3553 md) a0 tr s1 tr 1 2∧
   StdVerifyRow3410 raw 2202 12 s1 a1 tr s2 tr 1 2∧StdVerifyRow3410 raw 2202 12 s2 3 tr 228 tr 1 1)

-- Every complete physical token, including malformed 6,7, at an
-- arbitrary PA index p with room for all three bits.
include P in
theorem anyPhysicalToken3553(n p F:A.α)(hp:ltP A (A.succ (A.succ p)) n):
 ∃a0 a1 a2:Nat,bitSymbol3553 a0∧bitSymbol3553 a1∧bitSymbol3553 a2∧
 RawToken3442 A P n F (sc M p) a0 a1 a2:=by
 have hp1:ltP A (A.succ p) n:=lt_trans A C _ _ _ (lt_self_succ A C _) hp
 have hp0:ltP A p n:=lt_trans A C _ _ _ (lt_self_succ A C _) hp1
 obtain ⟨a0,ha0,h0⟩:=payloadInput3545 A P n p F hp0
 obtain ⟨a1,ha1,h1⟩:=payloadInput3545 A P n (A.succ p) F hp1
 obtain ⟨a2,ha2,h2⟩:=payloadInput3545 A P n (A.succ (A.succ p)) F hp
 refine ⟨a0,a1,a2,ha0,ha1,ha2,?_,h0,?_,?_⟩
 · simp only [scEq3005 A P]
   exact (lt_succ_le A C _ _).mpr ((succ_le_lt A C _ _).mpr hp)
 · simpa only [scEq3005 A P] using h1
 · simpa only [scEq3005 A P] using h2

-- Exact wrong token from ANY represented live token boundary and
-- arbitrary actual candidate read trit. No RawHead/grammar premise.
include P in
theorem invalidModeToken3553(raw:List Bool)(md:RawMode3553)(a0 a1 a2 tr:Nat)
 (n T origin i ip h W F:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hRows:StdMalformedModes3553 raw)(hPay:leP A (next3_3442 A P i) T)(hh:leP A h T)
 (h0:bitSymbol3553 a0)(h1:bitSymbol3553 a1)(h2:bitSymbol3553 a2)(ht:tr≤2)
 (hBad:¬validCode3553 md (tokenCode3553 a0 a1 a2))
 (hRaw:RawToken3442 A P n F ip a0 a1 a2)
 (hRead:pairAtI M W (cellAtI M (N 2202) (N 12) n T origin J h) (N tr))
 (hf:EchoFrame3426 A P (N 2202) (N 12) n T origin i W (N (rawModeState3553 md)) ip h):
 EchoFrame3426 A P (N 2202) (N 12) n T origin (next3_3442 A P i) W (N 228) (sc M (sc M ip)) h∧
 (∀j,leP A j (next3_3442 A P i)→¬(M).bit (stateAtI M (N 2202) (N 12) n T j (N 2202)) W):=by
 obtain ⟨s1,s2,hs1,hs2,hTable⟩:=hRows.1 md a0 a1 a2 tr h0 h1 h2 ht hBad
 have hTime:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) hPay
 have he:=invalidRawToken3545 A P raw (rawModeState3553 md) s1 s2 a0 a1 a2 tr (modeBound3553 md) hs1 hs2 n T origin i ip h W F hTrace hTime hh hRaw hRead hf hTable
 exact ⟨he,resetNoEarlierYes3545 A P raw n T origin _ _ _ W F hTrace hPay he⟩

-- A missing close/literal terminator at the actual right boundary
-- while in inside/first/stroke mode is an immediate physical reset.
include P in
theorem unfinishedMode3553(raw:List Bool)(md:RawMode3553)(tr:Nat)
 (n T origin i h W F:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hRows:StdMalformedModes3553 raw)(hPay:ltP A i T)(hh:leP A h T)
 (ht:tr≤2)(hBad:mustRejectRight3553 md)
 (hRead:pairAtI M W (cellAtI M (N 2202) (N 12) n T origin J h) (N tr))
 (hf:EchoFrame3426 A P (N 2202) (N 12) n T origin i W (N (rawModeState3553 md)) (sc M n) h):
 EchoFrame3426 A P (N 2202) (N 12) n T origin (sc M i) W (N 228) (sc M n) h∧
 (∀j,leP A j (sc M i)→¬(M).bit (stateAtI M (N 2202) (N 12) n T j (N 2202)) W):=by
 have hRow:=hRows.2.1 md tr ht hBad
 have hSym:inputSymbolI M n (sc M n) (N 3) F:=Or.inr (Or.inl ⟨rfl,rfl⟩)
 have hm:moveI M h h (N 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have hi:inputMoveI M (sc M n) (sc M n) (N 1) (sc M n):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
 have he:=echoStep3426 A P raw 2202 12 (rawModeState3553 md) 3 tr 228 1 1 (modeBound3553 md) (by decide)
    n T origin i (sc M n) (sc M n) h h W F hTrace hPay hh (le_refl A C _) hSym hRead hf hRow hm hi
 have hT:leP A (sc M i) T:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hPay
 exact ⟨he,resetNoEarlierYes3545 A P raw n T origin _ _ _ W F hTrace hT he⟩

-- Truncated token of one or two remaining actual raw bits at ANY
-- live scanner mode, including after arbitrary internal clause prefixes.
include P in
theorem truncatedMode3553(raw:List Bool)(md:RawMode3553)(tr:Nat)
 (n T origin i p h W F:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hRows:StdMalformedModes3553 raw)(hPay:leP A (next3_3442 A P i) T)(hh:leP A h T)
 (ht:tr≤2)(hn:n=A.succ p∨n=A.succ (A.succ p))
 (hRead:pairAtI M W (cellAtI M (N 2202) (N 12) n T origin J h) (N tr))
 (hf:EchoFrame3426 A P (N 2202) (N 12) n T origin i W (N (rawModeState3553 md)) (sc M p) h):
 ∃r,leP A r (next3_3442 A P i)∧EchoFrame3426 A P (N 2202) (N 12) n T origin r W (N 228) (sc M n) h∧
 (∀j,leP A j r→¬(M).bit (stateAtI M (N 2202) (N 12) n T j (N 2202)) W):=by
 have hTime:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) hPay
 have hp0:ltP A p n:=by
   rcases hn with he|he
   · rw [he];exact lt_self_succ A C _
   · rw [he];exact lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _)
 obtain ⟨a0,ha0,hBit0⟩:=payloadInput3545 A P n p F hp0
 have hLeft0:ltP A (sc M p) (sc M n):=by
   simp only [scEq3005 A P]
   apply (lt_succ_le A C _ _).mpr
   exact (succ_le_lt A C _ _).mpr hp0
 rcases hn with he|he
 · obtain ⟨s1,hs1,hStep,hReject⟩:=hRows.2.2.1 md a0 tr ha0 ht
   have hp:ltP A (sc M i) T:=lt_le_trans A C _ _ _ (scLt3442 A P _) (lt_le A _ _ hTime)
   have heq:sc M (sc M p)=sc M n:=by rw [he,scEq3005 A P p]
   have hr:=truncatedTokenOne3545 A P raw (rawModeState3553 md) s1 a0 tr (modeBound3553 md) hs1 n T origin i (sc M p) h W F
     hTrace hp hh heq hLeft0 hBit0 hRead hf hStep hReject
   have hR:leP A (sc M (sc M i)) (next3_3442 A P i):=scLe3442 A P _
   exact ⟨_,hR,hr,resetNoEarlierYes3545 A P raw n T origin _ _ _ W F hTrace (le_trans A C _ _ _ hR hPay) hr⟩
 · have hp1:ltP A (A.succ p) n:=by rw [he];exact lt_self_succ A C _
   obtain ⟨a1,ha1,hBit1⟩:=payloadInput3545 A P n (A.succ p) F hp1
   obtain ⟨s1,s2,hs1,hs2,hStep0,hStep1,hReject⟩:=hRows.2.2.2 md a0 a1 tr ha0 ha1 ht
   have heq:sc M (sc M (sc M p))=sc M n:=by rw [he];simp only [scEq3005 A P]
   have hLeft1:ltP A (sc M (sc M p)) (sc M n):=by rw [he];simp only [scEq3005 A P];exact lt_self_succ A C _
   have hBit1':inputSymbolI M n (sc M (sc M p)) (N a1) F:=by simpa only [scEq3005 A P] using hBit1
   have hr:=truncatedTokenTwo3545 A P raw (rawModeState3553 md) s1 s2 a0 a1 tr (modeBound3553 md) hs1 hs2 n T origin i (sc M p) h W F
      hTrace hTime hh heq hLeft0 hLeft1 hBit0 hBit1' hRead hf hStep0 hStep1 hReject
   exact ⟨_,le_refl A C _,hr,resetNoEarlierYes3545 A P raw n T origin _ _ _ W F hTrace hPay hr⟩

#print axioms modeBound3553
#print axioms anyPhysicalToken3553
#print axioms invalidModeToken3553
#print axioms unfinishedMode3553
#print axioms truncatedMode3553
end ATG.PAResearch.A3553
