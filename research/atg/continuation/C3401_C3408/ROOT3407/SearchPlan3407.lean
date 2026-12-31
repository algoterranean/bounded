import SearchCode3407
import SearchStep3379
namespace ATG.PAResearch.ROOT3407
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.Z3379
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem searchReadTotal3407(q b n T i W j:A.α)(h:sShape M q b n T i W)
    (hj:ltP A j (num M 2)):
    ∃a,leP A a (num M 2)∧sRead M q b n T i j a W:=by
  obtain ⟨⟨p,_,hp,hhead⟩,hcell⟩:=h.2.2.1 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
  obtain ⟨v,hv,hpair⟩:=hcell p hp
  exact ⟨v,hv,p,hp,(hhead p hp).mpr rfl,hpair⟩
include P in
theorem searchScanBound3407(s q a w0 w1:A.α)(hs:ltP A s q)
    (ha:leP A a (num M 3))(h0:leP A w0 (num M 2))(h1:leP A w1 (num M 2)):
    ltP A (sScanRow M s a w0 w1) (A.mul q (num M 36)):=by
  have hh:=scanDigitBound3237 A P _ _ 3 ha h0
  have hh:=scanDigitBound3237 A P _ _ 11 hh h1
  have hlast:ltP A (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) a) w0)) w1) (num M 36):=by
    rw [numSucc2973 A P 35];exact (lt_succ_le A C _ _).mpr hh
  have hm:leP A (A.mul (A.succ s) (num M 36)) (A.mul q (num M 36)):=by
    rw [mul_comm A C (A.succ s),mul_comm A C q]
    exact mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hs)
  rw [succ_mul A C] at hm
  unfold sScanRow
  exact lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ hlast) hm
include P in
theorem selectedSearchScan3407(q b n T i W F s:A.α)(h:sShape M q b n T i W)(hs:ltP A s q):
    ∃hh a w0 w1,leP A hh (sc M n)∧(M).bit (sInputAt M q b n T i hh) W∧
      leP A a (num M 3)∧inputSymbolI M n hh a F∧
      leP A w0 (num M 2)∧sRead M q b n T i (num M 0) w0 W∧
      leP A w1 (num M 2)∧sRead M q b n T i (num M 1) w1 W∧
      ltP A (sScanRow M s a w0 w1) (A.mul q (num M 36)):=by
  obtain ⟨hh,hhb,hhead⟩:=h.2.1
  have hhb':leP A hh (A.succ n):=by rwa [←scEq3005 A P]
  obtain ⟨a,ha,his⟩:=inputSymbolTotal3237 A P n hh F hhb'
  have jb(k:Nat)(hk:k<2):ltP A (num M k) (num M 2):=by
    rw [numSucc2973 A P 1];exact (lt_succ_le A C _ _).mpr (numMono2965 A P k 1 (by omega))
  obtain ⟨w0,h0,hr0⟩:=searchReadTotal3407 A P q b n T i W _ h (jb 0 (by decide))
  obtain ⟨w1,h1,hr1⟩:=searchReadTotal3407 A P q b n T i W _ h (jb 1 (by decide))
  exact ⟨hh,a,w0,w1,hhb,(hhead hh hhb).mpr rfl,ha,his,h0,hr0,h1,hr1,
    searchScanBound3407 A P s q a w0 w1 hs ha h0 h1⟩

def SearchWorkPlan3407(q b n T i r e W j:A.α):Prop:=
  ∃old new wr mv,leP A old i∧leP A old T∧(M).bit (sHeadAt M q b n T i j old) W∧
    leP A new (A.succ i)∧leP A new T∧
    leP A wr (num M 2)∧pairAtI M e (sAction M q b r j) wr∧
    leP A mv (num M 2)∧pairAtI M e (sAction M q b r (A.add (sc M (num M 2)) j)) mv∧
    moveI M old new mv
include P in
theorem searchWorkPlan3407(q b n T i r e W j:A.α)
    (hc:SearchCodeRows3407 A P q b e W)(hr:ltP A r (A.mul q (num M 36)))
    (hs:sShape M q b n T i W)(hi:ltP A i T)(hj:ltP A j (num M 2)):
    SearchWorkPlan3407 A P q b n T i r e W j:=by
  obtain ⟨⟨old,hoi,hoT,hhead⟩,_⟩:=hs.2.2.1 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
  have hj6:ltP A j (num M 6):=lt_le_trans A C _ _ _ hj (numMono2965 A P 2 6 (by decide))
  obtain ⟨wr,hwr,hwbit,_⟩:=searchActionDecode3407 A P q b e W r j hc hr hj6
  have hjmv:ltP A (A.add (sc M (num M 2)) j) (num M 6):=by
    rw [scEq3005 A P,←numSucc2973 A P 2]
    apply lt_le_trans A C _ (num M 5) _
    · rw [numAdd2973 A P 3 2];exact add_lt_mono_left A C _ _ _ hj
    · exact numMono2965 A P 5 6 (by decide)
  obtain ⟨mv,hmv,hmbit,_⟩:=searchActionDecode3407 A P q b e W r _ hc hr hjmv
  obtain ⟨new,hn,hm⟩:=moveTotal3237 A P old mv i hoi hmv
  exact ⟨old,new,wr,mv,hoi,hoT,(hhead old hoT).mpr rfl,hn,
    le_trans A C _ _ _ hn ((succ_le_lt A C _ _).mpr hi),hwr,hwbit,hmv,hmbit,hm⟩
include P in
theorem searchInputPlan3407(q b n r e W h:A.α)
    (hc:SearchCodeRows3407 A P q b e W)(hr:ltP A r (A.mul q (num M 36)))(hh:leP A h (sc M n)):
    ∃a new,leP A a (num M 2)∧pairAtI M e (sAction M q b r (num M 2)) a∧
      leP A new (sc M n)∧inputMoveI M h new a (sc M n):=by
  have hj:ltP A (num M 2) (num M 6):=by
    rw [numSucc2973 A P 5];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 2 5 (by decide))
  obtain ⟨a,ha,hA,_⟩:=searchActionDecode3407 A P q b e W r _ hc hr hj
  obtain ⟨new,hn,hm⟩:=inputMoveTotal3237 A P h a (sc M n) hh ha
  exact ⟨a,new,ha,hA,hn,hm⟩

include P in
theorem searchLivePlan3407(q b n T i e W F s:A.α)
    (h:Eval M (fun j=>if j=0 then q else b) (fun j=>if j=0 then e else W) (staticFormula .search))
    (hs:sShape M q b n T i W)(hi:ltP A i T)(hLive:ltP A s q):
    ∃hh a w0 w1 nextS act nextH oldL newL outAct,
      leP A hh (sc M n)∧(M).bit (sInputAt M q b n T i hh) W∧
      leP A a (num M 3)∧inputSymbolI M n hh a F∧
      leP A w0 (num M 2)∧sRead M q b n T i (num M 0) w0 W∧
      leP A w1 (num M 2)∧sRead M q b n T i (num M 1) w1 W∧
      let r:=sScanRow M s a w0 w1
      (leP A nextS (A.succ q)∧∀j,ltP A j b→
        ((M).bit (A.add (sCodeRow M q b r) j) e↔(M).bit (A.add (A.mul nextS b) j) W))∧
      leP A act (num M 2)∧pairAtI M e (sAction M q b r (num M 2)) act∧
      leP A nextH (sc M n)∧inputMoveI M hh nextH act (sc M n)∧
      (∀j,ltP A j (num M 2)→SearchWorkPlan3407 A P q b n T i r e W j)∧
      leP A oldL i∧leP A oldL T∧(M).bit (sOutLen M q b n T i oldL) W∧
      leP A outAct (num M 2)∧pairAtI M e (sAction M q b r (num M 5)) outAct∧
      OutMotion3407 A oldL newL outAct∧leP A newL (A.succ i)∧leP A newL T:=by
  obtain ⟨hh,a,w0,w1,hhb,hhead,ha,his,b0,r0,b1,r1,hr⟩:=
    selectedSearchScan3407 A P q b n T i W F s hs hLive
  let r:=sScanRow M s a w0 w1
  have hc:=searchCodeRows3407 A P q b e W h.2
  obtain ⟨nextS,hS,hbits⟩:=hc.1 r hr
  obtain ⟨act,nextH,hactB,hact,hH,hm⟩:=searchInputPlan3407 A P q b n r e W hh hc hr hhb
  obtain ⟨oldL,hli,hlT,hot,_⟩:=hs.2.2.2
  have hb:ltP A (num M 5) (num M 6):=by
    rw [numSucc2973 A P 5];exact lt_self_succ A C _
  obtain ⟨outAct,hOut,hOutBit,_⟩:=searchActionDecode3407 A P q b e W r _ hc hr hb
  obtain ⟨newL,hMotion,hnewi,hnewT⟩:=outMotionExists3407 A P oldL outAct i T hli hi
  exact ⟨hh,a,w0,w1,nextS,act,nextH,oldL,newL,outAct,hhb,hhead,ha,his,b0,r0,b1,r1,
    ⟨hS,hbits⟩,hactB,hact,hH,hm,fun j hj=>searchWorkPlan3407 A P q b n T i r e W j hc hr hs hi hj,
    hli,hlT,(hot oldL hlT).mpr rfl,hOut,hOutBit,hMotion,hnewi,hnewT⟩
#print axioms searchReadTotal3407
#print axioms searchScanBound3407
#print axioms selectedSearchScan3407
#print axioms searchWorkPlan3407
#print axioms searchInputPlan3407
#print axioms searchLivePlan3407
end ATG.PAResearch.ROOT3407
