import BareMajorant2877
import UniformSchema2853
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open ATG.PAResearch.L2669 ATG.PAResearch.L2685 ATG.PAResearch.L2717 ATG.PAResearch.L2773
open Arithmetic (feval push)
open Primrec
set_option maxHeartbeats 2000000

-- Actual boxed bounded formulas carry only the one free bound n.
theorem dallFree2877 {d:Nat}{t:PATerm}{f:DFormula}(ht:TBound2805 d t)
    (hf:FBound2805 (d+1) f):FBound2805 d (dallBelow t f):=by
  change ((TBound2805 (d+1+1) (.add (liftT (.var 0)) (.succ (.var 0))) ∧
    TBound2805 (d+1+1) (liftT (liftT t))) ∧ FBound2805 (d+1) f)
  refine ⟨⟨⟨?_,?_⟩,lift_bound2805 (lift_bound2805 ht)⟩,hf⟩
  · change 1<d+1+1;omega
  · change 0<d+1+1;omega

theorem boxFree2877(f:DFormula):FBound2805 1 (box2869 f):=by
  unfold box2869
  apply dallFree2877 (by change 0<1; omega : TBound2805 1 (.succ (.var 0)))
  apply dallFree2877 (by change 1<2; omega : TBound2805 2 (.succ (.var 1)))
  apply dallFree2877 (by change 2<3; omega : TBound2805 3 (.succ (.var 2)))
  apply dallFree2877 (by change 3<4; omega : TBound2805 4 (.succ (.var 3)))
  apply dallFree2877 (by change 4<5; omega : TBound2805 5 (.succ (.var 4)))
  apply substF_allbound2805
  intro i
  unfold boxMap2869
  split
  · change i<6;omega
  · trivial

def guardInstance2877(q:DFormula)(n:Nat):DFormula:=instAny q (PATerm.numeral n)
def guardInstanceBound2877{q:DFormula}(hq:Bounded q)(n:Nat):Bounded (guardInstance2877 q n):=.subst _ hq

theorem guardInstanceTruth2877(q:DFormula)(n:Nat):
    feval StandardNat (fun _=>(0:Nat)) (guardInstance2877 q n)↔feval StandardNat (qEnv2869 StandardNat n) q:=by
  rw [guardInstance2877,instAny_eval,numeralM_eval,std_numM]
  rfl

theorem guardInstanceProof2877{q:DFormula}(hq:Bounded q)(hfree:FBound2805 1 q)
    (truth:∀n:Nat,feval StandardNat (qEnv2869 StandardNat n) q)(n:Nat):
    Nonempty (HilbertPA (guardInstance2877 q n)):=
  exBounded_standard_complete2813 (.base (guardInstanceBound2877 hq n))
    (instBound2853 hfree (numeral_bound2805 _ n))
    (fun _=>0) ((guardInstanceTruth2877 q n).mpr (truth n))

theorem guardCodePR2877(q:DFormula):Primrec (fun n=>gnumDF (guardInstance2877 q n)):=
  form_encode_PR.comp (instAny_PR.comp (const q) numeral_PR2805)

theorem actualBoxInstanceProvable2877 {g:Nat→Nat}(G:StandardGraph g)
    (truth:∀e d:Nat,∃k≤g (Nat.pair e d),codedWitness2829 k (e,d))(n:Nat):
    Nonempty (HilbertPA (guardInstance2877 (box2869 (majorantMatrix2837 G pureSigma2Matrix2813)) n)):=
  guardInstanceProof2877 (boxBounded2869 (majorantBounded2837 G matrixBound2813))
    (boxFree2877 _) ((guardEquivBox2869 G StandardNat StandardNat_PA).mpr
      ((majorantGuardStandard2837 G _).mpr truth)) n

#print axioms boxFree2877
#print axioms guardInstanceTruth2877
#print axioms guardInstanceProof2877
#print axioms guardCodePR2877
#print axioms actualBoxInstanceProvable2877
end ATG.PAResearch.L2781
