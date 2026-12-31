import StrokeSyntax3434
import RewPhase3434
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

theorem tripleZero3434(x:A.α):tripleAt3434 A P x A.zero=x:=by
  unfold tripleAt3434
  rw [(C).mul0,(C).add0]

theorem tripleSucc3434(x k:A.α):
    tripleAt3434 A P x (A.succ k)=sc M (sc M (sc M (tripleAt3434 A P x k))):=by
  unfold tripleAt3434
  rw [(C).mulS,←add_assoc A C]
  rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0,(C).addS,(C).addS,(C).addS,show num M 0=A.zero from rfl,(C).add0]
  simp only [scEq3005 A P]

include P in
theorem tripleMono3434(x k L:A.α)(hk:leP A k L):
    leP A (tripleAt3434 A P x k) (tripleAt3434 A P x L):=by
  unfold tripleAt3434
  have hm:=mul_mono_left A C _ _ (num M 3) hk
  exact add_mono_left A C _ _ x hm

def StdStrokeRepeat3434(raw:List Bool)(q b s s1 s2:Nat):Prop:=
  ∀tr:Nat,tr≤1→StdStroke3426 raw q b s s1 s2 s 1 tr

-- Actual repeated 100 raw bit groups, seen at true physical input
-- positions. This premise is concrete input-bit data, not execution.
def RawStrokeRun3434(n ip F L:A.α):Prop:=
  ∀k,ltP A k L→
    let p:=tripleAt3434 A P ip k
    inputSymbolI M n p (num M 2) F∧
    inputSymbolI M n (sc M p) (num M 1) F∧
    inputSymbolI M n (sc M (sc M p)) (num M 1) F

include P in
theorem strokeAdvance3434(raw:List Bool)(q b s s1 s2:Nat)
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
    StrokeCore3434 A P (A.succ k) (num M q) (num M b) n T start origin W (num M s) ip h:=by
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
  have h3:=strokeThree3426 A P raw q b s s1 s2 s 1 tr hs hs1 hs2 (by omega)
    n T (tripleAt3434 A P start k) (tripleAt3434 A P ip k) (A.add h k) W F hTrace hTime hh hIP ha0 ha1 ha2 hRead hSt hIn hHead (hTable tr ht)
  have hShift:sc M (A.add h k)=A.add h (A.succ k):=shiftedSucc2989 A P h k
  rw [hShift,←tripleSucc3434 A P start k,←tripleSucc3434 A P ip k] at h3
  exact ⟨h3.1,h3.2.1,h3.2.2.1,fun p hp=>⟨(hKeep p hp).1.trans (h3.2.2.2 p hp).1,(hKeep p hp).2.trans (h3.2.2.2 p hp).2⟩⟩

-- All internal stroke tokens, not fixed exterior repetitions.
include P in
theorem strokeAll3434(raw:List Bool)(q b s s1 s2:Nat)
    (hs:s<q)(hs1:s1<q)(hs2:s2<q)
    (L n T start origin W F ip h k0:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdStrokeRepeat3434 raw q b s s1 s2)(hk0:leP A k0 L)
    (hEnd:leP A (tripleAt3434 A P start L) T)
    (hInputEnd:leP A (tripleAt3434 A P ip L) (sc M n))(hHeadEnd:leP A (A.add h L) T)
    (hRaw:RawStrokeRun3434 A P n ip F L)
    (hPayload:∀j,ltP A j L→∃tr:Nat,tr≤1∧pairAtI M W
       (cellAtI M (num M q) (num M b) n T origin J (A.add h j)) (num M tr))
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin start W (num M s) ip h):
    StrokeCore3434 A P k0 (num M q) (num M b) n T start origin W (num M s) ip h:=by
  let ρ:=strokeEnv3434 A L (num M q) (num M b) n T start origin W (num M s) ip h
  have h0:StrokeCore3434 A P A.zero (num M q) (num M b) n T start origin W (num M s) ip h:=by
    unfold StrokeCore3434
    rw [tripleZero3434 A P,tripleZero3434 A P,(C).add0]
    exact hBase
  have hb:feval E (Arithmetic.push A.zero ρ) strokeD3434:=
    (strokeExact3434 A P _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>h0)
  have hstep(k:A.α)(hprev:feval E (Arithmetic.push k ρ) strokeD3434):
      feval E (Arithmetic.push (A.succ k) ρ) strokeD3434:=by
    apply (strokeExact3434 A P _ _ _ _ _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
    exact strokeAdvance3434 A P raw q b s s1 s2 hs hs1 hs2 k L n T start origin W F ip h hTrace hTable hlt hEnd hInputEnd hHeadEnd hRaw hPayload
      ((strokeExact3434 A P _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
  exact (strokeExact3434 A P _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C strokeD3434 ρ hb hstep k0) hk0
#print axioms tripleZero3434
#print axioms tripleSucc3434
#print axioms tripleMono3434
#print axioms strokeAdvance3434
#print axioms strokeAll3434
end ATG.PAResearch.L3434
