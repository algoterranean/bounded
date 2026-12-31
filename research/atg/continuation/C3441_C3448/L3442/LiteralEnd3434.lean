import CapRewind3434
namespace ATG.PAResearch.L3434
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

structure LiteralEndCert3434(raw:List Bool)(q b s s1 s2 sg:Nat)(hit cap:Bool)
    (capS:Bool→Nat)(rew dst:Bool→Bool→Nat):Prop where
  live0:s<q
  live1:s1<q
  live2:s2<q
  capLive:∀j,capS j<q
  rewLive:∀j c,rew j c<q
  dstBound:∀j c,dst j c≤q+1
  endRows:∀tr:Nat,tr≤1→StdStroke3426 raw q b s s1 s2 (capS (hit || tr==sg)) 2 tr
  capRows:∀j,StdCap3434 raw q b (capS j) (rew j false) (rew j true) cap
  rewRows:∀j c,StdRew3434 raw q b (rew j c) (dst j c)

-- Entire actual end-of-literal at variable index v, when the examined
-- cell lies inside witness payload. Correct hit bit updated, exact
-- width cap bit updated, literal candidate rewind and inside mode.
-- 3 end-token rows + cap row + (v+1) rewind + marker row.
include P in
theorem literalEnd3434(raw:List Bool)(q b s s1 s2 sg:Nat)(hit cap:Bool)
    (capS:Bool→Nat)(rew dst:Bool→Bool→Nat)
    (n T i origin ip W F w width v:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hCert:LiteralEndCert3434 raw q b s s1 s2 sg hit cap capS rew dst)(hsg:sg≤1)
    (hV:ltP A v width)(hWidth:leP A (sc M width) T)
    (hEnd:ltP A (A.add (sc M (sc M (sc M (sc M i)))) (A.succ v)) T)
    (hIP:ltP A (sc M (sc M ip)) (sc M n))
    (h0:inputSymbolI M n ip (num M 2) F)
    (h1:inputSymbolI M n (sc M ip) (num M 1) F)
    (h2:inputSymbolI M n (sc M (sc M ip)) (num M 2) F)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s) ip (sc M v)):
    ∃newHit newCap:Bool,
      (newHit=true↔hit=true∨(if sg=1 then (M).bit v w else ¬(M).bit v w))∧
      (newCap=true↔cap=true∨A.succ v=width)∧
      EchoFrame3426 A P (num M q) (num M b) n T origin
        (sc M (A.add (sc M (sc M (sc M (sc M i)))) (A.succ v))) W
        (num M (dst newHit newCap)) (sc M (sc M (sc M ip))) A.zero:=by
  classical
  have hLen:leP A (A.succ v) width:=(succ_le_lt A C _ _).mpr hV
  have hh:leP A (sc M v) T:=by
    rw [scEq3005 A P]
    exact le_trans A C _ _ _ hLen (le_trans A C _ _ _ (show leP A width (sc M width) from by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth)
  obtain ⟨tr,htr,hReadOrig,hbit⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ _ hTape hV
  have hKeep:=hFrame.2.2.2
  have hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J (sc M v)) (num M tr):=
    (pairTransport3245 A P W W _ _ _ (hKeep _ hh).1 (hKeep _ hh).2).mp hReadOrig
  let newHit:=hit || tr==sg
  have hNewHit:newHit=true↔hit=true∨(if sg=1 then (M).bit v w else ¬(M).bit v w):=by
    have he:tr=sg↔(if sg=1 then (M).bit v w else ¬(M).bit v w):=by
      interval_cases sg
      · simp only [Nat.zero_ne_one,if_false]
        constructor
        · intro ht hb
          have he:=hbit.mpr hb
          omega
        · intro hn
          have ht:tr≠1:=fun he=>hn (hbit.mp he)
          omega
      · simpa using hbit
    simp [newHit,he]
  have ltSc(x:A.α):ltP A x (sc M x):=by rw [scEq3005 A P];exact lt_self_succ A C _
  have hTime:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (ltSc _) (le_trans A C _ _ _
    (lt_le A _ _ (ltSc _)) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hEnd)))
  have h3:=strokeThree3426 A P raw q b s s1 s2 (capS newHit) 2 tr hCert.live0 hCert.live1 hCert.live2
    (by have hc:=hCert.capLive newHit;omega)
    n T i ip (sc M v) W F hTrace hTime hh hIP h0 h1 h2 hRead hFrame.1 hFrame.2.1 hFrame.2.2.1 (hCert.endRows tr htr)
  have hAt:EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (sc M (sc M i))) W
      (num M (capS newHit)) (sc M (sc M (sc M ip))) (sc M (A.succ v)):=by
    have he:sc M (sc M v)=sc M (A.succ v):=by rw [scEq3005 A P v]
    rw [he] at h3
    exact ⟨h3.1,h3.2.1,h3.2.2.1,fun p hp=>⟨(hKeep p hp).1.trans (h3.2.2.2 p hp).1,(hKeep p hp).2.trans (h3.2.2.2 p hp).2⟩⟩
  have hip':leP A (sc M (sc M (sc M ip))) (sc M n):=by
    rw [scEq3005 A P (sc M (sc M ip))]
    exact (succ_le_lt A C _ _).mpr hIP
  obtain ⟨newCap,hC,hFinal⟩:=capRewind3434 A P raw q b (capS newHit) (rew newHit false) (rew newHit true)
    (dst newHit false) (dst newHit true) cap (hCert.capLive _) (hCert.rewLive _ _) (hCert.rewLive _ _) (hCert.dstBound _ _) (hCert.dstBound _ _)
    n T (sc M (sc M (sc M i))) origin (sc M (sc M (sc M ip))) W F w width (A.succ v)
    hTrace hEnd hWidth hLen hip' hTape hAt (hCert.capRows newHit) (hCert.rewRows newHit false) (hCert.rewRows newHit true)
  refine ⟨newHit,newCap,hNewHit,hC,?_⟩
  cases newCap <;> exact hFinal
#print axioms literalEnd3434
end ATG.PAResearch.L3434
