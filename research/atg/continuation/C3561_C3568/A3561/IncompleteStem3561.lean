import MalformedModes3553
import ShortLiteral3545
namespace ATG.PAResearch.A3561
open ATG.PAResearch.A3553 ATG.PAResearch.A3545 ATG.PAResearch.A3537
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3458
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C"=>core_of_literal_PA A P
local notation "M"=>actual_PA_words A P
local notation "N"=>num M
local notation "J"=>num M 2

-- Exact actual BFS ordinals for all sign/hit/cap combinations.
-- No closing token or candidate variable name required.
def StdStemRows3561(raw:List Bool):Prop:=
 ∀sg hit cap:Bool,∃sign1 sign2 f1 f2 s1 s2:Nat,
 StdSignPrelude3442 raw 2202 12 (fullInside3537 hit cap) sign1 sign2
   (rawModeState3553 (.first sg hit cap)) f1 f2 (rawModeState3553 (.stroke sg hit cap)) (if sg then 1 else 0)∧
 s1<2202∧s2<2202∧StdStrokeRepeat3434 raw 2202 12 (rawModeState3553 (.stroke sg hit cap)) s1 s2∧
 (∀x:Nat,x=1∨x=2→StdToken3442 raw 2202 12 (rawModeState3553 (.stroke sg hit cap)) s1 s2 228 2 1 x 2 1 1)

-- Execute a genuine sign token alone, stopping before the first
-- mandatory stroke. This covers a missing or malformed first stroke.
include P in
theorem actualSignOnly3561(raw:List Bool)(sg hit cap:Bool)(n T origin i ip W F:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hRows:StdStemRows3561 raw)(hPay:leP A (next3_3442 A P i) T)
 (hRaw:RawToken3442 A P n F ip 1 2 (if sg then 1 else 2))
 (hRead:pairAtI M W (cellAtI M (N 2202) (N 12) n T origin J A.zero) (N 2))
 (hBase:EchoFrame3426 A P (N 2202) (N 12) n T origin i W (N (fullInside3537 hit cap)) ip A.zero):
 EchoFrame3426 A P (N 2202) (N 12) n T origin (next3_3442 A P i) W
   (N (rawModeState3553 (.first sg hit cap))) (next3_3442 A P ip) A.zero:=by
 obtain ⟨s1,s2,f1,f2,t1,t2,hCert,_,_,_,_⟩:=hRows sg hit cap
 have hsg:(if (if sg then 1 else 0:Nat)=1 then 1 else 2:Nat)=if sg then 1 else 2:=by cases sg <;> decide
 obtain ⟨hp,ha0,ha1,ha2⟩:=hRaw
 have hTime:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) hPay
 have he:=tokenThree3442 A P raw 2202 12 (fullInside3537 hit cap) s1 s2 (rawModeState3553 (.first sg hit cap))
   1 2 (if sg then 1 else 2) 2 1 2 hCert.insideLive hCert.signLive1 hCert.signLive2 (by have ht:=hCert.firstLive;omega)
   n T origin i ip (next3_3442 A P ip) A.zero A.zero W F hTrace hTime (zero_le A C _) hp ha0 ha1 ha2 hRead hBase
   (hsg ▸ hCert.signRows) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (inputRight3442 A P n _ hp)
 exact he

-- Execute sign and mandatory stroke plus an arbitrary internal
-- number of actual extra stroke4 tokens, at most candidate width.
-- This leaves a genuine stroke-mode physical frame, regardless of
-- whether the raw source ever terminates the literal.
include P in
theorem actualStem3561(raw:List Bool)(sg hit cap:Bool)(n T origin i ip W F w width k:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hRows:StdStemRows3561 raw)
 (hWidth:leP A (sc M width) T)(hk:leP A k width)
 (hRawSign:RawToken3442 A P n F ip 1 2 (if sg then 1 else 2))
 (hRawFirst:RawToken3442 A P n F (next3_3442 A P ip) 2 1 1)
 (hRaw:RawStrokeRun3434 A P n (next3_3442 A P (next3_3442 A P ip)) F k)
 (hPay:leP A (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) k) T)
 (hInp:leP A (tripleAt3434 A P (next3_3442 A P (next3_3442 A P ip)) k) (sc M n))
 (hTape:WitnessTape3434 A P (N 2202) (N 12) n T origin W w width)
 (hBase:EchoFrame3426 A P (N 2202) (N 12) n T origin i W (N (fullInside3537 hit cap)) ip A.zero):
 EchoFrame3426 A P (N 2202) (N 12) n T origin (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) k) W
   (N (rawModeState3553 (.stroke sg hit cap))) (tripleAt3434 A P (next3_3442 A P (next3_3442 A P ip)) k) (sc M k):=by
 let start:=next3_3442 A P (next3_3442 A P i)
 let qip:=next3_3442 A P (next3_3442 A P ip)
 obtain ⟨sign1,sign2,f1,f2,s1,s2,hCert,hs1,hs2,hRepeat,_⟩:=hRows sg hit cap
 have hsg:(if (if sg then 1 else 0:Nat)=1 then 1 else 2:Nat)=if sg then 1 else 2:=by cases sg <;> decide
 have hT:ltP A (sc M (sc M (next3_3442 A P i))) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) (le_trans A C _ _ _ (add_ge_left A _ _) hPay)
 have hSign:RawToken3442 A P n F ip 1 2 (if (if sg then 1 else 0:Nat)=1 then 1 else 2):=hsg.symm ▸ hRawSign
 have hF:=signPrelude3442 A P raw 2202 12 (fullInside3537 hit cap) sign1 sign2 (rawModeState3553 (.first sg hit cap))
   f1 f2 (rawModeState3553 (.stroke sg hit cap)) (if sg then 1 else 0)
   n T origin i ip W F hTrace hCert hT hSign hRawFirst hTape.1 hBase
 have hHead(j:A.α):A.add (M).one j=sc M j:=by rw [add_comm A C];rfl
 have hHeadB:leP A (A.add (M).one k) T:=by
   rw [hHead,scEq3005 A P]
   have hW:leP A (A.succ width) T:=by simpa only [scEq3005 A P] using hWidth
   obtain ⟨r,hr⟩:=hk
   exact le_trans A C _ _ _ ⟨r,by rw [succ_add A C,hr]⟩ hW
 have hPayload(j:A.α)(hj:ltP A j k):∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (N 2202) (N 12) n T origin J (A.add (M).one j)) (N tr):=by
   obtain ⟨tr,htr,hread,_⟩:=witnessRead3434 A P (N 2202) (N 12) n T origin W w width j hTape (lt_le_trans A C _ _ _ hj hk)
   rw [hHead];exact ⟨tr,htr,hread⟩
 have he:=strokeAll3434 A P raw 2202 12 (rawModeState3553 (.stroke sg hit cap)) s1 s2 hCert.strokeLive hs1 hs2
    k n T start origin W F qip (M).one k hTrace hRepeat (le_refl A C _) hPay hInp hHeadB hRaw hPayload hF
 change EchoFrame3426 A P (N 2202) (N 12) n T origin (tripleAt3434 A P start k) W (N (rawModeState3553 (.stroke sg hit cap)))
   (tripleAt3434 A P qip k) (A.add (M).one k) at he
 rwa [hHead] at he

-- Actual marked candidate's read trit at the end of any such stem:
-- a payload bit or the true right sentinel, not a hypothetical symbol.
include P in
theorem stemRead3561(q b n T origin W w width k:A.α)
 (hk:leP A k width)(hTape:WitnessTape3434 A P q b n T origin W w width):
 ∃tr:Nat,tr≤2∧pairAtI M W (cellAtI M q b n T origin J (sc M k)) (N tr):=by
 rcases (le_lt_or_eq A C _ _).mp hk with h|rfl
 · obtain ⟨tr,ht,hr,_⟩:=witnessRead3434 A P q b n T origin W w width k hTape h
   exact ⟨tr,by omega,hr⟩
 · exact ⟨2,by decide,hTape.2.1⟩

-- At the actual width sentinel, a further stroke4 or literal end5
-- cannot read a payload bit, so the real fixed machine resets now.
include P in
theorem stemSentinelReset3561(raw:List Bool)(sg hit cap:Bool)(x:Nat)
 (n T origin i ip W F w width:A.α)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) n T T (embedWord2973 A raw) W F)
 (hRows:StdStemRows3561 raw)(hx:x=1∨x=2)
 (hPay:leP A (next3_3442 A P i) T)(hWidth:leP A (sc M width) T)
 (hRaw:RawToken3442 A P n F ip 2 1 x)
 (hTape:WitnessTape3434 A P (N 2202) (N 12) n T origin W w width)
 (hBase:EchoFrame3426 A P (N 2202) (N 12) n T origin i W (N (rawModeState3553 (.stroke sg hit cap))) ip (sc M width)):
 EchoFrame3426 A P (N 2202) (N 12) n T origin (next3_3442 A P i) W (N 228) (sc M (sc M ip)) (sc M width)∧
 (∀j,leP A j (next3_3442 A P i)→¬(M).bit (stateAtI M (N 2202) (N 12) n T j (N 2202)) W):=by
 obtain ⟨sign1,sign2,f1,f2,s1,s2,hCert,hs1,hs2,_,hReject⟩:=hRows sg hit cap
 have hTime:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) hPay
 have he:=invalidRawToken3545 A P raw (rawModeState3553 (.stroke sg hit cap)) s1 s2 2 1 x 2 hCert.strokeLive hs1 hs2
   n T origin i ip (sc M width) W F hTrace hTime hWidth hRaw hTape.2.1 hBase (hReject x hx)
 exact ⟨he,resetNoEarlierYes3545 A P raw n T origin _ _ _ W F hTrace hPay he⟩

#print axioms actualSignOnly3561
#print axioms actualStem3561
#print axioms stemRead3561
#print axioms stemSentinelReset3561
end ATG.PAResearch.A3561
