import CropTraceUnique3419
namespace ATG.PAResearch.Z3419
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404 ATG.PAResearch.Z3411
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 7000000
set_option maxRecDepth 15000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C
local notation "H" => expanded_base A C

def WorkTail3419(q b n T Z i W:A.α):Prop:=
  ∀j p,ltP A j (num M 2)→leP A p T→ltP A Z p→
    pairAtI M W (sCellAt M q b n T i j p) A.zero

include P in
theorem workTailStep3419(q b n T Z i e W F:A.α)
    (hi:leP A i Z)(hs:sShape M q b n T i W)
    (h:sStep M q b n T i e W F)(hTail:WorkTail3419 A P q b n T Z i W):
    WorkTail3419 A P q b n T Z (sc M i) W:=by
  intro j p hj hp hzp
  have old:=hTail j p hj hp hzp
  obtain ⟨s,hs',hb,hLive,hFreeze⟩:=h
  by_cases hlt:ltP A s q
  · obtain ⟨ip,hip,hIp,a,ha,ha',w0,hw0,w1,hw1,hr,hn,hin,hw,ho⟩:=hLive ((strictPA3085 A P _ _).mpr hlt)
    obtain ⟨oldH,hold,hOld,new,hnew,hNew,wr,hwr,hWr,mv,hmv,hMv,hm,hu⟩:=hw j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
    have hoZ:=searchHeadWithin3419 A P q b n T Z i W j oldH hs hi hj hold hOld
    have hne:p≠oldH:=fun he=>lt_not_le A C _ _ hzp (he.symm ▸ hoZ)
    obtain ⟨h0,h1⟩:=(hu p hp).2 hne
    exact (pairTransport3245 A P W W _ _ A.zero h0 h1).mp old
  · have hterm:=not_lt_le A C _ _ hlt
    have hSame:SearchSame3404 A P q b n T i (sc M i) W W:=
      searchSame3404 A P q b n T i (sc M i) W W
        (fun a ha=>(hFreeze hterm a (lt_le A _ _ ha) ((strictPA3085 A P _ _).mpr ha)).symm)
    obtain ⟨h0,h1⟩:=hSame.cell j p hj hp
    exact (pairTransport3245 A P W W _ _ A.zero h0 h1).mpr old

-- Literal tail blankness, actual large history W at string index1.
def tailFormula3419:Formula:=
  let i:=free 4;let z:=free 5
  (all (numeral 2) fun j=>imp (lt j (numeral 2)) (all dynT fun p=>imp (lt z p)
    (twoBitValue (dynCell .search i j p) zero 1))) 0
def tailD3419:DFormula:=.imp (dle (.var 0) (.var 5)) (trueChecker3157 tailFormula3419 cropEqNum3419 cropEqStr3419)

include P in
theorem tailExact3419(q b n T Z i W:A.α):
    feval X (cropEqEnv3419 A i q b n T Z A.zero W) tailD3419↔
      (leP A i Z→WorkTail3419 A P q b n T Z i W):=by
  unfold tailD3419
  change (feval X _ (dle _ _)→feval X _ (trueChecker3157 _ _ _))↔_
  rw [Arithmetic.dle_eval X H,trueCheckerExact3157 A P]
  apply imp_congr Iff.rfl
  change (∀j,leP A j (num M 2)→ltI M j (num M 2)→∀p,leP A p T→ltI M Z p→
    (_∧_)∨(_∧_∧_)∨(_∧_∧_))↔_
  constructor
  · intro h j p hj hp hz
    have hh:=h j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj) p hp ((strictPA3085 A P _ _).mpr hz)
    rcases hh with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h j hj hj' p hp hz
    have hh:=h j p ((strictPA3085 A P _ _).mp hj') hp ((strictPA3085 A P _ _).mp hz)
    rcases hh with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

include P in
theorem actualSearchWorkTail3419(q b n T Z e W F:A.α)(hz:leP A Z T)
    (h:SearchPrefix3399 A P q b n T T e W F):∀i,leP A i Z→WorkTail3419 A P q b n T Z i W:=by
  let ρ:A.Env:=fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then Z else if j=5 then A.zero else W
  have env(i:A.α):Arithmetic.push i ρ=cropEqEnv3419 A i q b n T Z A.zero W:=by
    funext j;rcases j with _|_|_|_|_|_|_|j<;>rfl
  have hb:feval X (Arithmetic.push A.zero ρ) tailD3419:=by
    apply Eq.mpr (congrArg (fun e:A.Env=>feval X e tailD3419) (env A.zero))
    apply (tailExact3419 A P _ _ _ _ _ _ _).mpr
    intro _ j p hj hp hz'
    have h0:=(searchInitExact3411 A P q b n T e W F).mp h.init
    exact (h0.2.2.1 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).2 p hp
  have hs(i:A.α)(hh:feval X (Arithmetic.push i ρ) tailD3419):
      feval X (Arithmetic.push (A.succ i) ρ) tailD3419:=by
    have hh':=Eq.mp (congrArg (fun e:A.Env=>feval X e tailD3419) (env i)) hh
    apply Eq.mpr (congrArg (fun e:A.Env=>feval X e tailD3419) (env (A.succ i)))
    apply (tailExact3419 A P _ _ _ _ _ _ _).mpr
    intro hi
    have hi':ltP A i Z:=(succ_le_lt A C _ _).mp hi
    have hile:leP A i Z:=lt_le A _ _ hi'
    rw [←scEq3005 A P]
    exact workTailStep3419 A P q b n T Z i e W F hile (h.shape i (le_trans A C _ _ _ hile hz))
      (h.step i (lt_le_trans A C _ _ _ hi' hz)) ((tailExact3419 A P _ _ _ _ _ _ _).mp hh' hile)
  intro i hi
  have hh:=expanded_induction A C tailD3419 ρ hb hs i
  exact (tailExact3419 A P _ _ _ _ _ _ _).mp (Eq.mp (congrArg (fun e:A.Env=>feval X e tailD3419) (env i)) hh) hi

#print axioms workTailStep3419
#print axioms tailExact3419
#print axioms actualSearchWorkTail3419
end ATG.PAResearch.Z3419
