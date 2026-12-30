import FiniteGuardProof2877
import NativeProofFamily2853
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open ATG.PAResearch.L2669 ATG.PAResearch.L2685 ATG.PAResearch.L2717 ATG.PAResearch.L2773
open Arithmetic (feval push)
open Primrec
set_option maxHeartbeats 1000000

def guardProofRel2877(q:DFormula)(p n:Nat):Prop:=
  numericProofPlus p (gnumDF (guardInstance2877 q n))=true

theorem guardProofPR2877(q:DFormula):PrimrecRel (guardProofRel2877 q):=
  Primrec.eq.comp (numericProofPlus_PR.comp fst ((guardCodePR2877 q).comp snd)) (const true)

theorem guardProofExact2877(q:DFormula)(n:Nat):
    (∃p,guardProofRel2877 q p n)↔Nonempty (HilbertPA (guardInstance2877 q n)):=
  ((normOf_numeric (fun _=>0) _).symm.trans (normOf_standard (fun _=>0) _))

theorem guardProofTotalIff2877(q:DFormula)(hq:Bounded q)(hfree:FBound2805 1 q):
    (∀n:Nat,∃p,guardProofRel2877 q p n)↔∀n:Nat,feval StandardNat (qEnv2869 StandardNat n) q:=by
  constructor
  · intro h n
    obtain ⟨p⟩:=(guardProofExact2877 q n).mp (h n)
    exact (guardInstanceTruth2877 q n).mp (hilbert_sound2805 StandardNat StandardNat_PA _ p)
  · intro h n
    exact (guardProofExact2877 q n).mpr (guardInstanceProof2877 hq hfree h n)

theorem boxedProofTotalIff2877{g:Nat→Nat}(G:StandardGraph g):
    (∀n:Nat,∃p,guardProofRel2877 (box2869 (majorantMatrix2837 G pureSigma2Matrix2813)) p n)↔
      ∀e d:Nat,∃k≤g (Nat.pair e d),codedWitness2829 k (e,d):=by
  exact (guardProofTotalIff2877 _ (boxBounded2869 (majorantBounded2837 G matrixBound2813)) (boxFree2877 _)).trans
    ((guardEquivBox2869 G StandardNat StandardNat_PA).trans (majorantGuardStandard2837 G _))

def leastGuardProof2877(q:DFormula)(p n:Nat):Prop:=
  guardProofRel2877 q p n ∧∀i<p,¬guardProofRel2877 q i n

theorem leastGuardProofPR2877(q:DFormula):PrimrecRel (leastGuardProof2877 q):=by
  have h := (guardProofPR2877 q).not.forall_mem_list.comp (list_range.comp fst) snd
  have h' : PrimrecRel (fun (k:Nat)(n:Nat)=>∀i<k,¬guardProofRel2877 q i n) :=
    h.of_eq (by intro a;simp)
  exact (guardProofPR2877 q).and h'

theorem leastGuardProofTotal2877{g:Nat→Nat}(G:StandardGraph g)
    (truth:∀e d:Nat,∃k≤g (Nat.pair e d),codedWitness2829 k (e,d))(n:Nat):
    ∃!p,leastGuardProof2877 (box2869 (majorantMatrix2837 G pureSigma2Matrix2813)) p n:=by
  classical
  let q:=box2869 (majorantMatrix2837 G pureSigma2Matrix2813)
  have he:∃p,guardProofRel2877 q p n:=(boxedProofTotalIff2877 G).mpr truth n
  let p:=Nat.find he
  have hp:leastGuardProof2877 q p n:=⟨Nat.find_spec he,fun j hj=>Nat.find_min he hj⟩
  refine ⟨p,hp,?_⟩
  intro j hj
  by_contra hn
  rcases Nat.lt_or_gt_of_ne hn with hl|hl
  · exact hp.2 j hl hj.1
  · exact hj.2 p hl hp.1

#print axioms guardProofPR2877
#print axioms guardProofExact2877
#print axioms guardProofTotalIff2877
#print axioms boxedProofTotalIff2877
#print axioms leastGuardProofPR2877
#print axioms leastGuardProofTotal2877
end ATG.PAResearch.L2781
