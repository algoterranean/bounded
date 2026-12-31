import CropEq3419
import SearchInitKeep3411
namespace ATG.PAResearch.Z3419
open ATG.PAResearch.Z3411
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3269
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 7000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C

include P in
theorem searchCropRowZero3419(q b n T Z e W V F:A.α)(hz:leP A Z T)
    (hW:SearchPrefix3399 A P q b n T T e W F)(hV:SearchPrefix3399 A P q b n Z Z e V F):
    SearchCropSame3419 A P q b n T Z A.zero W V:=by
  have hzt:leP A A.zero T:=zero_le A C _
  have hzz:leP A A.zero Z:=zero_le A C _
  have hs:=hW.shape A.zero hzt
  have ht:=hV.shape A.zero hzz
  have h0:=(searchInitExact3411 A P q b n T e W F).mp hW.init
  have h0':=(searchInitExact3411 A P q b n Z e V F).mp hV.init
  refine ⟨shapeHot3269 A P _ _ _ _ _ (zero_le A C _) (zero_le A C _) ht.1 hs.1 h0'.1 h0.1 rfl,
    shapeHot3269 A P _ _ _ _ _ (zero_le A C _) (zero_le A C _) ht.2.1 hs.2.1 h0'.2.1 h0.2.1 rfl,?_,?_,?_,?_⟩
  · intro j p hj hp
    have hJ:ltI M j (num M 2):=(strictPA3085 A P _ _).mpr hj
    obtain ⟨s,_,hst,hst'⟩:=(hs.2.2.1 j (lt_le A _ _ hj) hJ).1
    obtain ⟨s',_,hsz,hsz'⟩:=(ht.2.2.1 j (lt_le A _ _ hj) hJ).1
    have eq:A.zero=s:=(hst' _ hzt).mp (h0.2.2.1 j (lt_le A _ _ hj) hJ).1
    have eq':A.zero=s':=(hsz' _ hzz).mp (h0'.2.2.1 j (lt_le A _ _ hj) hJ).1
    rw [←eq] at hst'
    rw [←eq'] at hsz'
    exact (hsz' p hp).trans (hst' p (le_trans A C _ _ _ hp hz)).symm
  · intro j p hj hp
    have hJ:ltI M j (num M 2):=(strictPA3085 A P _ _).mpr hj
    exact pairBits3269 A P V W _ _ A.zero
      ((h0'.2.2.1 j (lt_le A _ _ hj) hJ).2 p hp)
      ((h0.2.2.1 j (lt_le A _ _ hj) hJ).2 p (le_trans A C _ _ _ hp hz))
  · intro j hj
    obtain ⟨lW,_,hlW,hotW,tailW⟩:=hs.2.2.2
    obtain ⟨lV,_,hlV,hotV,tailV⟩:=ht.2.2.2
    have eW:A.zero=lW:=(hotW _ hzt).mp h0.2.2.2
    have eV:A.zero=lV:=(hotV _ hzz).mp h0'.2.2.2
    subst lW;subst lV
    exact (hotV j hj).trans (hotW j (le_trans A C _ _ _ hj hz)).symm
  · intro j hj
    obtain ⟨lW,_,hlW,hotW,tailW⟩:=hs.2.2.2
    obtain ⟨lV,_,hlV,hotV,tailV⟩:=ht.2.2.2
    have eW:A.zero=lW:=(hotW _ hzt).mp h0.2.2.2
    have eV:A.zero=lV:=(hotV _ hzz).mp h0'.2.2.2
    subst lW;subst lV
    exact ⟨fun h=>False.elim (tailV j hj (zero_le A C _) h),fun h=>False.elim (tailW j (le_trans A C _ _ _ hj hz) (zero_le A C _) h)⟩


-- Actual full search traces at different horizons; literal induction
-- over shared rows. No cross-horizon row-comparison assumption.
include P in
theorem searchCropTraceUnique3419(q b n T Z e W V F:A.α)(hz:leP A Z T)
    (hW:SearchPrefix3399 A P q b n T T e W F)(hV:SearchPrefix3399 A P q b n Z Z e V F):
    ∀i,leP A i Z→SearchCropSame3419 A P q b n T Z i W V:=by
  have hRW:=searchPrefixRank3411 A P q b n T e W F hW
  have hRV:=searchPrefixRank3411 A P q b n Z e V F hV
  let ρ:A.Env:=fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then Z else if j=5 then V else W
  have env(i:A.α):Arithmetic.push i ρ=cropEqEnv3419 A i q b n T Z V W:=by
    funext j;rcases j with _|_|_|_|_|_|_|j<;>rfl
  have hb:feval X (Arithmetic.push A.zero ρ) cropBoundEqD3419:=by
    apply Eq.mpr (congrArg (fun e:A.Env=>feval X e cropBoundEqD3419) (env A.zero))
    exact (cropBoundEqExact3419 A P _ _ _ _ _ _ _ _).mpr (fun _=>searchCropRowZero3419 A P q b n T Z e W V F hz hW hV)
  have hs(i:A.α)(hh:feval X (Arithmetic.push i ρ) cropBoundEqD3419):
      feval X (Arithmetic.push (A.succ i) ρ) cropBoundEqD3419:=by
    have hh':=Eq.mp (congrArg (fun e:A.Env=>feval X e cropBoundEqD3419) (env i)) hh
    apply Eq.mpr (congrArg (fun e:A.Env=>feval X e cropBoundEqD3419) (env (A.succ i)))
    apply (cropBoundEqExact3419 A P _ _ _ _ _ _ _ _).mpr
    intro hi
    have hi':ltP A i Z:=(succ_le_lt A C _ _).mp hi
    have hile:leP A i Z:=lt_le A _ _ hi'
    have hn:leP A (sc M i) Z:=by rwa [scEq3005 A P]
    rw [←scEq3005 A P]
    exact searchCropStepUnique3419 A P q b n T Z i e W V F hz hile
      ((cropBoundEqExact3419 A P _ _ _ _ _ _ _ _).mp hh' hile) hRW hRV
      (hW.shape i (le_trans A C _ _ _ hile hz)) (hV.shape i hile)
      (hW.shape _ (le_trans A C _ _ _ hn hz)) (hV.shape _ hn)
      (hW.step i (lt_le_trans A C _ _ _ hi' hz)) (hV.step i hi')
  intro i hi
  have hh:=expanded_induction A C cropBoundEqD3419 ρ hb hs i
  exact (cropBoundEqExact3419 A P _ _ _ _ _ _ _ _).mp
    (Eq.mp (congrArg (fun e:A.Env=>feval X e cropBoundEqD3419) (env i)) hh) hi

#print axioms searchCropRowZero3419
#print axioms searchCropTraceUnique3419
end ATG.PAResearch.Z3419
