import ActualCompiler3393
import StaticStep3401
import SearchPlan3407
namespace ATG.PAResearch.D3436
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237
open ATG.PAResearch.D3372 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.D3388
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3353 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3393 ATG.PAResearch.Z3395 ATG.PAResearch.A3401 ATG.PAResearch.ROOT3407
open ATG.PAResearch.Z3379
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem actualCoreReady3436 (q b e r:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else r) (staticFormula .decision)):
    CoreReady A P (wrapParams A P q b e r):=by
  have hq:=sourcePositive A P q b e r hs
  apply readyOfPlanBound A P _ (planFromSource A P q b e r hq hs)
  intro x w v hx hw hv o ho
  exact actualGlobalDest A P (setOut3372 A (corePlanEnv A (wrapParams A P q b e r) x w v) o) hq ho

include P in
theorem coreScan3436 (x a w v:A.α):
    sScanRow M (A.add (num M 67) x) a w v=wrapOrdinal A P x a w v:=by
  unfold sScanRow wrapOrdinal localScan
  change A.add (A.mul (A.add (num M 67) x) (num M 36)) (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) a) w)) v)=_
  rw [add_mul A C,←numMul2981 A P,mul_comm A C x (num M 36),mul_add A C,←mul_assoc A C,←numMul2981 A P]
  simp only [add_assoc A C]

include P in
theorem coreOrdinalBound3436 (q x a w v:A.α)(hx:ltP A x (coreCnt A P q))
    (ha:leP A a (num M 3))(hw:leP A w (num M 2))(hv:leP A v (num M 2)):
    ltP A (wrapOrdinal A P x a w v) (cnt A P (wrapQ A P q)):=by
  rw [←coreScan3436 A P]
  exact searchScanBound3407 A P _ _ _ _ _ (add_lt_mono_left A C _ _ _ hx) ha hw hv

include P in
theorem corePackedCert3436(q b e R B W x a w v:A.α)(o c:RowVals A)
    (hsrc:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision))
    (hBits:RowBits A P wrappedRowsD (wrapParams A P q b e R) (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) B)
    (hR:RankLocal3229 A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) W)
    (hx:ltP A x (coreCnt A P q))(ha:ltP A a (num M 4))(hw:ltP A w (num M 3))(hv:ltP A v (num M 3))
    (hc:CoreRel A P (wrapParams A P q b e R) x w v c)
    (hco:fromWrapped A o c.d=c)
    (hroute:Route A P (coreCnt A P q) c.d o.d o.out):
    let r:=sScanRow M (A.add (num M 67) x) a w v
    let Q:=wrapQ A P q
    let Bwidth:=(M).length (A.succ Q)
    leP A o.d (A.succ Q) ∧
    (∀j,ltP A j Bwidth→((M).bit (A.add (sCodeRow M Q Bwidth r) j) B↔rankBit3229 A P W Bwidth o.d j)) ∧
    (∀j:Nat,j<6→pairAtI M B (sAction M Q Bwidth r (num M j)) (actVal A o j)):=by
  dsimp
  let ρ:=wrapParams A P q b e R
  let Q:=wrapQ A P q
  let Bwidth:=(M).length (A.succ Q)
  let r:=sScanRow M (A.add (num M 67) x) a w v
  have hr:ltP A r (cnt A P Q):=by
    rw [show r=wrapOrdinal A P x a w v from coreScan3436 A P x a w v]
    apply coreOrdinalBound3436 A P q x a w v hx
    · rw [numSucc2973 A P 3] at ha;exact (lt_succ_le A C _ _).mp ha
    · rw [numSucc2973 A P 2] at hw;exact (lt_succ_le A C _ _).mp hw
    · rw [numSucc2973 A P 2] at hv;exact (lt_succ_le A C _ _).mp hv
  have ho:RowRel A P wrappedRowsD r ρ o:=by
    apply (wrappedExact A P o r ρ).mpr
    apply Or.inr
    apply (coreWrapExact A P o r ρ).mpr
    refine ⟨x,a,w,v,c.d,coreScan3436 A P x a w v,hx,ha,hw,hv,?_,hroute⟩
    rwa [hco]
  obtain ⟨u,hu,hud,hub,huu⟩:=wrappedLegalUnique A P r ρ rfl (actualCoreReady3436 A P q b e R hsrc) hr
  have he:o=u:=huu o ho
  have hd:leP A o.d (A.succ Q):=he.symm ▸ hud
  have huniq:∀u,RowRel A P wrappedRowsD r ρ u→u=o:=fun t ht=>(huu t ht).trans he.symm
  refine ⟨hd,destFromBits A P wrappedRowsD ρ Q Bwidth B W r o rfl rfl hBits hr hR ho huniq hd,?_⟩
  intro j hj
  obtain ⟨k,hk,hkEq⟩:=finiteIndex2973 A P (actVal A o j) 2 (he.symm ▸ hub j hj)
  rw [hkEq]
  exact actionFromBits A P wrappedRowsD ρ Q Bwidth B r o rfl hBits hr ho huniq j k hj (by omega) hkEq
#print axioms actualCoreReady3436
#print axioms coreScan3436
#print axioms coreOrdinalBound3436
#print axioms corePackedCert3436
end ATG.PAResearch.D3436
