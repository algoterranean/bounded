import FixedRows3370
namespace ATG.PAResearch.L3370
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3362
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 4

include P in
theorem numEq3370(a b:Nat):(num M a=num M b)↔a=b:=⟨fun h=>numInj2981 A P h,fun h=>congrArg (num M) h⟩
include P in
theorem scNum3370(a:Nat):sc M (num M a)=num M (a+1):=by rw [scEq3005 A P,numSucc2973 A P]
include P in
theorem oneNum3370:(M).one=num M 1:=(zero_add A C _).symm

noncomputable def initHead3370(k:Nat)(j:A.α):A.α:=by
  classical
  exact if j=J then num M (min k 2) else A.zero
noncomputable def initCell3370(k:Nat)(j p:A.α):A.α:=by
  classical
  exact if j=J then
    if k>0∧p=num M 0 then num M 2
    else if k>1∧p=num M 1 then num M 1
    else if k>2∧p=num M 2 then num M 2
    else A.zero
  else A.zero
def initWrNat3370(k j:Nat):Nat:=if j=4 then if k=1 then 1 else 2 else 0
def initMvNat3370(k j:Nat):Nat:=if j=4∧k<2 then 2 else 1
noncomputable def initWr3370(k:Nat)(j:A.α):A.α:=by
  classical
  exact if j=J then if k=1 then num M 1 else num M 2 else A.zero
noncomputable def initMv3370(k:Nat)(j:A.α):A.α:=by
  classical
  exact if j=J∧k<2 then num M 2 else num M 1

theorem initWrNum3370(k j:Nat):initWr3370 A P k (num M j)=num M (initWrNat3370 k j):=by
  classical
  by_cases h:j=4 <;> by_cases hk:k=1 <;>
    simp [initWr3370,initWrNat3370,numEq3370 A P,h,hk,show num M 0=A.zero from rfl]
theorem initMvNum3370(k j:Nat):initMv3370 A P k (num M j)=num M (initMvNat3370 k j):=by
  classical
  simp only [initMv3370,initMvNat3370,numEq3370 A P]
  split <;> rfl

theorem initScan3370(k:Nat)(hk:k<3)(j:A.α):
    initCell3370 A P k j (initHead3370 A P k j)=A.zero:=by
  classical
  interval_cases k <;> by_cases h:j=J <;> simp [initCell3370,initHead3370,h,numEq3370 A P]

theorem initMove3370(k:Nat)(hk:k<3)(j:A.α):
    moveI M (initHead3370 A P k j) (initHead3370 A P (k+1) j) (initMv3370 A P k j):=by
  classical
  interval_cases k <;> by_cases h:j=J <;> simp [initHead3370,initMv3370,h,moveI,oneNum3370 A P,scNum3370 A P,numEq3370 A P]

theorem initUpdate3370(k:Nat)(hk:k<3)(j p:A.α):
    (p=initHead3370 A P k j→initCell3370 A P (k+1) j p=initWr3370 A P k j)∧
    (p≠initHead3370 A P k j→initCell3370 A P (k+1) j p=initCell3370 A P k j p):=by
  classical
  interval_cases k <;> by_cases h:j=J
  all_goals try {simp [initCell3370,initHead3370,initWr3370,h,numEq3370 A P]}
  all_goals by_cases h0:p=num M 0
  all_goals try {subst p;simp [initCell3370,initHead3370,initWr3370,h,numEq3370 A P]}
  all_goals by_cases h1:p=num M 1
  all_goals try {subst p;simp [initCell3370,initHead3370,initWr3370,h,numEq3370 A P]}
  all_goals by_cases h2:p=num M 2
  all_goals try {subst p;simp [initCell3370,initHead3370,initWr3370,h,numEq3370 A P]}
  all_goals simp [initCell3370,initHead3370,initWr3370,h,h0,h1,h2,numEq3370 A P]

-- The actual initial states 0,1,2 enter states 1,2,3 on the
-- zero-scan rows. Standard serialized code bits, not model assumptions.
def InitCert3370(raw:List Bool)(q b:Nat):Prop:=
  ∀k,k<3→let r:=stdScan3362 k 0 0 0 0 0 0
    beValue (stdDest3362 raw q b r)=k+1∧StdPair3362 raw (stdAction3362 q b r 5) 1∧
    ∀j,j<5→StdPair3362 raw (stdAction3362 q b r j) (initWrNat3370 k j)∧
      StdPair3362 raw (stdAction3362 q b r (6+j)) (initMvNat3370 k j)
include P in
theorem moveField3370(j:Nat):(M).add (sc M (num M 5)) (num M j)=num M (6+j):=by
  rw [scNum3370 A P]
  change A.add (num M 6) (num M j)=_
  rw [←numAdd2973 A P]

include P in
theorem initStep3370(raw:List Bool)(q b k:Nat)(hq:3≤q)(hk:k<3)(n T W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (num M k) T)(hCert:InitCert3370 raw q b)
    (hFrame:Frame3370 A P (num M q) (num M b) n T (num M k) (num M k) W (initHead3370 A P k) (initCell3370 A P k)):
    Frame3370 A P (num M q) (num M b) n T (num M (k+1)) (num M (k+1)) W
      (initHead3370 A P (k+1)) (initCell3370 A P (k+1)):=by
  obtain ⟨hd,hiAct,hActs⟩:=hCert k hk
  obtain ⟨hw,hIn,hState⟩:=zeroScan3370 A P raw q b k (k+1) n T (num M k) W F _ _
    (by omega) (by omega) hTrace hi hFrame (fun j _=>initScan3370 A P k hk j) hd
  let r:=stdScan3362 k 0 0 0 0 0 0
  have hAct:pairAtI M (embedWord2973 A raw) (actionAtI M (num M q) (num M b) (num M r) (num M 5)) (M).one:=by
    rw [actionNum3362 A P,oneNum3370 A P]
    exact embeddedPair3362 A P raw _ _ hiAct
  have hWr(j:A.α)(hj:ltP A j (num M 5)):pairAtI M (embedWord2973 A raw)
      (actionAtI M (num M q) (num M b) (num M r) j) (initWr3370 A P k j):=by
    obtain ⟨a,ha,he⟩:=finiteIndex2973 A P j 5 (lt_le A _ _ hj)
    have hlt:a<5:=Nat.lt_of_le_of_ne ha (fun h=>((strictPA3085 A P _ _).mpr hj).2 (he.trans (congrArg (num M) h)))
    subst j
    rw [actionNum3362 A P,initWrNum3370 A P]
    exact embeddedPair3362 A P raw _ _ (hActs a hlt).1
  have hMv(j:A.α)(hj:ltP A j (num M 5)):pairAtI M (embedWord2973 A raw)
      (actionAtI M (num M q) (num M b) (num M r) ((M).add (sc M (num M 5)) j)) (initMv3370 A P k j):=by
    obtain ⟨a,ha,he⟩:=finiteIndex2973 A P j 5 (lt_le A _ _ hj)
    have hlt:a<5:=Nat.lt_of_le_of_ne ha (fun h=>((strictPA3085 A P _ _).mpr hj).2 (he.trans (congrArg (num M) h)))
    subst j
    rw [moveField3370 A P,actionNum3362 A P,initMvNum3370 A P]
    exact embeddedPair3362 A P raw _ _ (hActs a hlt).2
  have h:=frameAdvance3370 A P (num M q) (num M b) n T (num M k) (num M r) _ W (num M k) (num M (k+1))
    _ _ _ _ _ _ hFrame (hTrace.shape (num M k) (lt_le A _ _ hi)) hState hIn hAct hw hWr hMv
    (fun j _=>initMove3370 A P k hk j) (fun j p _ _=>initUpdate3370 A P k hk j p)
  rw [scNum3370 A P] at h
  exact h

-- Actual blank initialization reaches stage1 fallback entry in three
-- physical historical rows, on arbitrary represented input F.
include P in
theorem initReach3370(raw:List Bool)(q b:Nat)(hq:3≤q)(n T W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTime:leP A (num M 3) T)(hCert:InitCert3370 raw q b):
    Frame3370 A P (num M q) (num M b) n T (num M 3) (num M 3) W
      (initHead3370 A P 3) (initCell3370 A P 3):=by
  have h0:Frame3370 A P (num M q) (num M b) n T (num M 0) (num M 0) W
      (initHead3370 A P 0) (initCell3370 A P 0):=by
    have hh:initHead3370 A P 0=(fun _=>A.zero):=by
      classical
      funext j
      simp [initHead3370,show num M 0=A.zero from rfl]
    have hv:initCell3370 A P 0=(fun _ _=>A.zero):=by
      classical
      funext j p
      simp [initCell3370]
    rw [hh,hv];exact blankFrame3370 A P _ _ _ _ _ _ _ hTrace
  have h1:=initStep3370 A P raw q b 0 hq (by decide) n T W F hTrace
    (lt_le_trans A C _ _ _ (numLt3362 A P 0 3 (by decide)) hTime) hCert h0
  have h2:=initStep3370 A P raw q b 1 hq (by decide) n T W F hTrace
    (lt_le_trans A C _ _ _ (numLt3362 A P 1 3 (by decide)) hTime) hCert h1
  exact initStep3370 A P raw q b 2 hq (by decide) n T W F hTrace
    (lt_le_trans A C _ _ _ (numLt3362 A P 2 3 (by decide)) hTime) hCert h2
#print axioms initScan3370
#print axioms initMove3370
#print axioms initUpdate3370
#print axioms initStep3370
#print axioms initReach3370
end ATG.PAResearch.L3370
