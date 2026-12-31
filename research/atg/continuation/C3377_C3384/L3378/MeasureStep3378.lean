import MeasureLive3378
namespace ATG.PAResearch.L3378
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 3

-- Exact same historical body scan row: both heads advance, actual one
-- written on tape3, every other tape3 cell's two bits preserved.
include P in
theorem measureStep3378(raw:List Bool)(q b:Nat)(hq:6<q)(n T i k W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(hk:ltP A k n)(hPos:leP A (sc M k) T)
    (hState:(M).bit (stateAtI M (num M q) (num M b) n T i (num M 4)) W)
    (hInput:(M).bit (inputAtI M (num M q) (num M b) n T i (sc M k)) W)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J (sc M k)) W)
    (hTable:StdMeasure3378 raw q b):
    let q':=num M q
    let b':=num M b
    let ip:=sc M k
    (M).bit (stateAtI M q' b' n T (sc M i) (num M 4)) W∧
    (M).bit (inputAtI M q' b' n T (sc M i) (sc M ip)) W∧
    (M).bit (headAtI M q' b' n T (sc M i) J (sc M ip)) W∧
    pairAtI M W (cellAtI M q' b' n T (sc M i) J ip) (M).one∧
    ∀p,leP A p T→p≠ip→
       ((M).bit (cellAtI M q' b' n T (sc M i) J p) W↔(M).bit (cellAtI M q' b' n T i J p) W)∧
       ((M).bit (sc M (cellAtI M q' b' n T (sc M i) J p)) W↔(M).bit (sc M (cellAtI M q' b' n T i J p)) W):=by
  classical
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  let ip:=sc M k
  obtain ⟨r,hWork,hIN,hacts⟩:=measureLive3378 A P raw q b hq n T i k W F hTrace hi (lt_le A _ _ hk) hState hInput hTable
  simp only [((strictPA3085 A P _ _).mpr hk).2,if_false] at hacts
  obtain ⟨hs,hwr,hmv,hia⟩:=hacts
  obtain ⟨ia,_,hIa,p,_,hp,hm⟩:=hIN
  have he:ia=num M 2:=pairUnique3229 A P e _ _ _ hIa hia
  subst ia
  have hlt:ltP A ip (sc M n):=by rw [show ip=A.succ k from scEq3005 A P k,scEq3005 A P];exact (lt_succ_le A C _ _).mpr ((succ_le_lt A C _ _).mpr hk)
  have hpEq:p=sc M ip:=inputMoveUnique3269 A P ip p (sc M ip) (num M 2) (sc M n) hm
    (Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr hlt,rfl⟩⟩))
  subst p
  obtain ⟨_,hh,hw,hkeep⟩:=overwriteRight3338 A P q' b' n T i r e W J ip (M).one
     (tapeLt3370 A P 3 (by decide)) (hTrace.shape i (lt_le A _ _ hi)) hWork hPos hHead hwr hmv
  exact ⟨hs,hp,hh,hw,fun p hp hne=>⟨(hkeep p hp hne).1.symm,(hkeep p hp hne).2.symm⟩⟩
#print axioms measureStep3378
end ATG.PAResearch.L3378
