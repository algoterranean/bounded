import Moves3237
import RankCopies3237
namespace ATG.PAResearch.L3237
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual decoded command supplies one planned successor state/input head
-- and a legal write/move on every physical work tape.
def WorkPlan3237(q b n T i r E W j:A.α):Prop:=
  ∃old new wr mv,leP A old i∧leP A old T∧(M).bit (headAtI M q b n T i j old) W∧
    leP A new (A.succ i)∧leP A new T∧
    leP A wr (num M 2)∧pairAtI M E (actionAtI M q b r j) wr∧
    leP A mv (num M 2)∧pairAtI M E (actionAtI M q b r (A.add (sc M (num M 5)) j)) mv∧
    moveI M old new mv
include P in
theorem workPlan3237(q b n T i r E W j:A.α)
    (hc:CodeRows3229 A P q b E W)(hr:ltP A r (A.mul q (num M 972)))
    (hs:shapeI2997 M q b n T i W)(hi:ltP A i T)(hj:ltP A j (num M 5)):
    WorkPlan3237 A P q b n T i r E W j:=by
  obtain ⟨⟨old,hoi,hoT,hhead⟩,_⟩:=hs.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
  have hj11:ltP A j (num M 11):=lt_le_trans A C _ _ _ hj (numMono2965 A P 5 11 (by decide))
  obtain ⟨wr,hwr,hwbit,_⟩:=codeActionDecode3229 A P q b E W r j hc hr hj11
  have hjmv:ltP A (A.add (sc M (num M 5)) j) (num M 11):=by
    rw [scEq3005 A P,←numSucc2973 A P 5,numAdd2973 A P 6 5]
    exact add_lt_mono_left A C _ _ _ hj
  obtain ⟨mv,hmv,hmbit,_⟩:=codeActionDecode3229 A P q b E W r _ hc hr hjmv
  obtain ⟨new,hn,hm⟩:=moveTotal3237 A P old mv i hoi hmv
  exact ⟨old,new,wr,mv,hoi,hoT,(hhead old hoT).mpr rfl,hn,
    le_trans A C _ _ _ hn ((succ_le_lt A C _ _).mpr hi),hwr,hwbit,hmv,hmbit,hm⟩
include P in
theorem inputPlan3237(q b n r E W h:A.α)
    (hc:CodeRows3229 A P q b E W)(hr:ltP A r (A.mul q (num M 972)))(hh:leP A h (sc M n)):
    ∃a new,leP A a (num M 2)∧pairAtI M E (actionAtI M q b r (num M 5)) a∧
      leP A new (sc M n)∧inputMoveI M h new a (sc M n):=by
  have hj:ltP A (num M 5) (num M 11):=by
    rw [numSucc2973 A P 10];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 5 10 (by decide))
  obtain ⟨a,ha,hA,_⟩:=codeActionDecode3229 A P q b E W r _ hc hr hj
  obtain ⟨new,hn,hm⟩:=inputMoveTotal3237 A P h a (sc M n) hh ha
  exact ⟨a,new,ha,hA,hn,hm⟩

-- Generic actual successor command before packing; no arbitrary code axiom.
include P in
theorem liveRowPlan3237(q b n T i e W F s:A.α)
    (h:Static3229 A P q b e W)(hs:shapeI2997 M q b n T i W)
    (hi:ltP A i T)(hs':ltP A s q):
    ∃hh a w0 w1 w2 w3 w4 nextS act nextH,
      leP A hh (sc M n)∧(M).bit (inputAtI M q b n T i hh) W∧
      leP A a (num M 3)∧inputSymbolI M n hh a F∧
      readI M q b n T i A.zero w0 W∧
      readI M q b n T i (num M 1) w1 W∧
      readI M q b n T i (num M 2) w2 W∧
      readI M q b n T i (num M 3) w3 W∧
      readI M q b n T i (num M 4) w4 W∧
      destRel3229 A P q b e W (scanRowI M s a w0 w1 w2 w3 w4) nextS∧
      pairAtI M e (actionAtI M q b (scanRowI M s a w0 w1 w2 w3 w4) (num M 5)) act∧
      leP A nextH (sc M n)∧inputMoveI M hh nextH act (sc M n)∧
      ∀j,ltP A j (num M 5)→ WorkPlan3237 A P q b n T i (scanRowI M s a w0 w1 w2 w3 w4) e W j:=by
  obtain ⟨hh,a,w0,w1,w2,w3,w4,hhb,hhead,ha,his,r0,r1,r2,r3,r4,hr⟩:=
    selectedScan3237 A P q b n T i W F s hs hs'
  let r:=scanRowI M s a w0 w1 w2 w3 w4
  have hc:=codeRows3229 A P q b e W h.2
  obtain ⟨nextS,hS,_⟩:=(actualCodeDecode3229 A P q b e W r h hr).1
  obtain ⟨act,nextH,_,hact,hH,hm⟩:=inputPlan3237 A P q b n r e W hh hc hr hhb
  exact ⟨hh,a,w0,w1,w2,w3,w4,nextS,act,nextH,hhb,hhead,ha,his,r0,r1,r2,r3,r4,hS,hact,hH,hm,
    fun j hj=>workPlan3237 A P q b n T i r e W j hc hr hs hi hj⟩
#print axioms workPlan3237
#print axioms inputPlan3237
#print axioms liveRowPlan3237
end ATG.PAResearch.L3237
