import Token3442
import FullLiteral3434
namespace ATG.PAResearch.L3442
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

noncomputable def next3_3442(x:A.α):A.α:=sc M (sc M (sc M x))
theorem next3Le3442(x:A.α):leP A x (next3_3442 A P x):=
  le_trans A C _ _ _ (scLe3442 A P _) (le_trans A C _ _ _ (scLe3442 A P _) (scLe3442 A P _))
theorem next3Lt3442(x:A.α):ltP A (sc M (sc M x)) (next3_3442 A P x):=scLt3442 A P _

structure StdSignPrelude3442(raw:List Bool)(q b inside sign1 sign2 first f1 f2 stroke sg:Nat):Prop where
  insideLive:inside<q
  signLive1:sign1<q
  signLive2:sign2<q
  firstLive:first<q
  f1Live:f1<q
  f2Live:f2<q
  strokeLive:stroke<q
  signRows:StdToken3442 raw q b inside sign1 sign2 first 1 2 (if sg=1 then 1 else 2) 2 1 2
  firstRows:StdToken3442 raw q b first f1 f2 stroke 2 1 1 2 2 2

-- Original actual sign token 010 (positive) or011 (negative), then
-- first mandatory 100 stroke. Starts with candidate at origin marker2,
-- ends at payload head1, entire candidate and actual input preserved.
include P in
theorem signPrelude3442(raw:List Bool)(q b inside sign1 sign2 first f1 f2 stroke sg:Nat)
    (n T origin i ip W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hCert:StdSignPrelude3442 raw q b inside sign1 sign2 first f1 f2 stroke sg)
    (hTime:ltP A (sc M (sc M (next3_3442 A P i))) T)
    (hRawSign:RawToken3442 A P n F ip 1 2 (if sg=1 then 1 else 2))
    (hRawFirst:RawToken3442 A P n F (next3_3442 A P ip) 2 1 1)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M inside) ip A.zero):
    EchoFrame3426 A P (num M q) (num M b) n T origin (next3_3442 A P (next3_3442 A P i)) W
      (num M stroke) (next3_3442 A P (next3_3442 A P ip)) (M).one:=by
  obtain ⟨hp0,ha0,ha1,ha2⟩:=hRawSign
  have hi0:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P i)
    (le_trans A C _ _ _ (scLe3442 A P _) (le_trans A C _ _ _ (scLe3442 A P _) (lt_le A _ _ hTime)))
  have hFirst:=tokenThree3442 A P raw q b inside sign1 sign2 first 1 2 (if sg=1 then 1 else 2) 2 1 2
    hCert.insideLive hCert.signLive1 hCert.signLive2 (by have ht:=hCert.firstLive;omega)
    n T origin i ip (next3_3442 A P ip) A.zero A.zero W F hTrace hi0 (zero_le A C _) hp0 ha0 ha1 ha2 hRead hBase hCert.signRows
    (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (inputRight3442 A P n _ hp0)
  obtain ⟨hp1,hb0,hb1,hb2⟩:=hRawFirst
  exact tokenThree3442 A P raw q b first f1 f2 stroke 2 1 1 2 2 2
    hCert.firstLive hCert.f1Live hCert.f2Live (by have ht:=hCert.strokeLive;omega)
    n T origin (next3_3442 A P i) (next3_3442 A P ip) (next3_3442 A P (next3_3442 A P ip)) A.zero (M).one W F
    hTrace hTime (zero_le A C _) hp1 hb0 hb1 hb2 hRead hFirst hCert.firstRows
    (Or.inr (Or.inr ⟨rfl,(zero_add A C _).symm⟩)) (inputRight3442 A P n _ hp1)

-- One complete literal from inside clause back to inside clause.
-- Exact semantic recurrence: hit becomes actual OR of previous hit
-- and literal value under w; cap becomes OR of old flag and exact
-- maximum-width sentinel. All physical token, address, and rewind rows.
include P in
theorem clauseLiteral3442(raw:List Bool)(q b inside sign1 sign2 first f1 f2 stroke s1 s2 sg:Nat)(hit cap:Bool)
    (capS:Bool→Nat)(rew dst:Bool→Bool→Nat)
    (n T origin i ip W F w width v:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hPrelude:StdSignPrelude3442 raw q b inside sign1 sign2 first f1 f2 stroke sg)
    (hLiteral:LiteralEndCert3434 raw q b stroke s1 s2 sg hit cap capS rew dst)(hsg:sg≤1)
    (hStroke:StdStrokeRepeat3434 raw q b stroke s1 s2)
    (hV:ltP A v width)(hWidth:leP A (sc M width) T)
    (hRawSign:RawToken3442 A P n F ip 1 2 (if sg=1 then 1 else 2))
    (hRawFirst:RawToken3442 A P n F (next3_3442 A P ip) 2 1 1)
    (hRawStroke:RawStrokeRun3434 A P n (next3_3442 A P (next3_3442 A P ip)) F v)
    (hRawEnd:RawToken3442 A P n F (tripleAt3434 A P (next3_3442 A P (next3_3442 A P ip)) v) 2 1 2)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M inside) ip A.zero)
    (hEnd:ltP A (A.add (sc M (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) v))) (A.succ v)) T):
    ∃newHit newCap:Bool,
      (newHit=true↔hit=true∨(if sg=1 then (M).bit v w else ¬(M).bit v w))∧
      (newCap=true↔cap=true∨A.succ v=width)∧
      EchoFrame3426 A P (num M q) (num M b) n T origin
        (sc M (A.add (sc M (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) v))) (A.succ v))) W
        (num M (dst newHit newCap)) (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P ip)) v)) A.zero:=by
  let start:=next3_3442 A P (next3_3442 A P i)
  let qip:=next3_3442 A P (next3_3442 A P ip)
  let endRow:=tripleAt3434 A P start v
  have hStart:leP A start endRow:=add_ge_left A _ _
  have hEndB:leP A endRow T:=le_trans A C _ _ _ (next3Le3442 A P _)
    (le_trans A C _ _ _ (scLe3442 A P _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hEnd)))
  have hTime:ltP A (sc M (sc M (next3_3442 A P i))) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) (le_trans A C _ _ _ hStart hEndB)
  have hStartFrame:=signPrelude3442 A P raw q b inside sign1 sign2 first f1 f2 stroke sg n T origin i ip W F hTrace
    hPrelude hTime hRawSign hRawFirst hTape.1 hBase
  obtain ⟨hIP,h0,h1,h2⟩:=hRawEnd
  exact fullLiteral3434 A P raw q b stroke s1 s2 sg hit cap capS rew dst n T start origin qip W F w width v hTrace hLiteral hsg hStroke
    hV hWidth hRawStroke hTape hStartFrame hEnd hIP h0 h1 h2
#print axioms next3Le3442
#print axioms next3Lt3442
#print axioms signPrelude3442
#print axioms clauseLiteral3442
end ATG.PAResearch.L3442
