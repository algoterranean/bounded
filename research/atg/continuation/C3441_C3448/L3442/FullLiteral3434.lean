import LiteralEnd3434
import StrokePhase3434
namespace ATG.PAResearch.L3434
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

theorem onePlus3434(x:A.α):A.add (M).one x=sc M x:=by
  rw [scEq3005 A P,show (M).one=A.succ A.zero from (oneNum3370 A P).trans (numSucc2973 A P 0),succ_add A C,zero_add A C]

-- Complete internally arbitrary variable-name literal after initial
-- sign and first mandatory stroke. Exactly v further 100 tokens,
-- then 101 terminator, cap-check, complete rewind to inside mode.
include P in
theorem fullLiteral3434(raw:List Bool)(q b s s1 s2 sg:Nat)(hit cap:Bool)
    (capS:Bool→Nat)(rew dst:Bool→Bool→Nat)
    (n T start origin ip W F w width v:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hCert:LiteralEndCert3434 raw q b s s1 s2 sg hit cap capS rew dst)(hsg:sg≤1)
    (hStroke:StdStrokeRepeat3434 raw q b s s1 s2)
    (hV:ltP A v width)(hWidth:leP A (sc M width) T)
    (hRaw:RawStrokeRun3434 A P n ip F v)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin start W (num M s) ip (M).one)
    (hEnd:ltP A (A.add (sc M (sc M (sc M (sc M (tripleAt3434 A P start v))))) (A.succ v)) T)
    (hIP:ltP A (sc M (sc M (tripleAt3434 A P ip v))) (sc M n))
    (h0:inputSymbolI M n (tripleAt3434 A P ip v) (num M 2) F)
    (h1:inputSymbolI M n (sc M (tripleAt3434 A P ip v)) (num M 1) F)
    (h2:inputSymbolI M n (sc M (sc M (tripleAt3434 A P ip v))) (num M 2) F):
    ∃newHit newCap:Bool,
      (newHit=true↔hit=true∨(if sg=1 then (M).bit v w else ¬(M).bit v w))∧
      (newCap=true↔cap=true∨A.succ v=width)∧
      EchoFrame3426 A P (num M q) (num M b) n T origin
        (sc M (A.add (sc M (sc M (sc M (sc M (tripleAt3434 A P start v))))) (A.succ v))) W
        (num M (dst newHit newCap)) (sc M (sc M (sc M (tripleAt3434 A P ip v)))) A.zero:=by
  have sub(x:A.α):leP A x (sc M x):=by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  let r:=tripleAt3434 A P start v
  let p:=tripleAt3434 A P ip v
  have hb:leP A r T:=le_trans A C _ _ _ (sub _) (le_trans A C _ _ _ (sub _) (le_trans A C _ _ _ (sub _) (le_trans A C _ _ _ (sub _)
    (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hEnd)))))
  have hi:leP A p (sc M n):=le_trans A C _ _ _ (sub _) (le_trans A C _ _ _ (sub _) (lt_le A _ _ hIP))
  have hh:leP A (A.add (M).one v) T:=by
    rw [onePlus3434 A P,scEq3005 A P]
    have hv:leP A (A.succ v) width:=(succ_le_lt A C _ _).mpr hV
    exact le_trans A C _ _ _ hv (le_trans A C _ _ _ (sub _) hWidth)
  have hp:∀j,ltP A j v→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (A.add (M).one j)) (num M tr):=by
    intro j hj
    rw [onePlus3434 A P]
    obtain ⟨tr,ht,hr,_⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ _ hTape (lt_trans A C _ _ _ hj hV)
    exact ⟨tr,ht,hr⟩
  have hs:=strokeAll3434 A P raw q b s s1 s2 hCert.live0 hCert.live1 hCert.live2 v n T start origin W F ip (M).one v
    hTrace hStroke (le_refl A C _) hb hi hh hRaw hp hFrame
  unfold StrokeCore3434 at hs
  rw [onePlus3434 A P] at hs
  exact literalEnd3434 A P raw q b s s1 s2 sg hit cap capS rew dst n T r origin p W F w width v hTrace hCert hsg
    hV hWidth hEnd hIP h0 h1 h2 hTape hs
#print axioms onePlus3434
#print axioms fullLiteral3434
end ATG.PAResearch.L3434
