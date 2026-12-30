import GuardMajorant2869
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Arithmetic (feval push)
set_option maxHeartbeats 2000000

-- Every five-universal bounded matrix can be represented by one
-- universal bound on a box, using only actual bounded syntax.
def boxMap2869:TS:=fun i=>if i<5 then .var i else .zero
def box2869(f:DFormula):DFormula:=
  dallBelow (.succ (.var 0))
  (dallBelow (.succ (.var 1))
  (dallBelow (.succ (.var 2))
  (dallBelow (.succ (.var 3))
  (dallBelow (.succ (.var 4))
    (substF boxMap2869 f)))))
def boxBounded2869{f:DFormula}(hf:Bounded f):Bounded (box2869 f):=
  .all _ (.all _ (.all _ (.all _ (.all _ (.subst _ hf)))))

def env52869(A:Arithmetic.{0})(a b c d e:A.α):A.Env:=
  push e (push d (push c (push b (push a (fun _=>A.zero)))))

theorem boxModel2869(A:Arithmetic.{0})(P:ModelsPA A)(f:DFormula)(z:A.α):
    feval A (qEnv2869 A z) (box2869 f)↔
      ∀a,leP A a z→∀b,leP A b z→∀c,leP A c z→∀d,leP A d z→∀e,leP A e z→
        feval A (env52869 A a b c d e) f:=by
  have he(a b c d e:A.α):Arithmetic.envT A (push e (push d (push c (push b (push a (qEnv2869 A z)))))) boxMap2869 =
    env52869 A a b c d e:=by
    funext i;rcases i with _|_|_|_|_|i <;> rfl
  simp only [box2869,pure_dall A P,Arithmetic.substF_eval,he]
  change (∀a,ltP A a (A.succ z)→∀b,ltP A b (A.succ z)→∀c,ltP A c (A.succ z)→∀d,ltP A d (A.succ z)→∀e,ltP A e (A.succ z)→feval A (env52869 A a b c d e) f)↔_
  simp only [lt_succ_le A (core_of_literal_PA A P)]

theorem boxAll2869(A:Arithmetic.{0})(P:ModelsPA A)(f:DFormula):
    (∀z,feval A (qEnv2869 A z) (box2869 f))↔
    ∀a b c d e,feval A (env52869 A a b c d e) f:=by
  let C:=core_of_literal_PA A P
  constructor
  · intro h a b c d e
    let z:=A.add (A.add (A.add (A.add a b) c) d) e
    have h1:leP A a (A.add a b):=add_ge_left A _ _
    have h2:leP A b (A.add a b):=add_ge_right A C _ _
    have h3:leP A (A.add a b) (A.add (A.add a b) c):=add_ge_left A _ _
    have h4:leP A c (A.add (A.add a b) c):=add_ge_right A C _ _
    have h5:leP A (A.add (A.add a b) c) (A.add (A.add (A.add a b) c) d):=add_ge_left A _ _
    have h6:leP A d (A.add (A.add (A.add a b) c) d):=add_ge_right A C _ _
    have h7:leP A (A.add (A.add (A.add a b) c) d) z:=add_ge_left A _ _
    have h8:leP A e z:=add_ge_right A C _ _
    let trans := le_trans A C
    exact (boxModel2869 A P f z).mp (h z)
      a (trans _ _ _ h1 (trans _ _ _ h3 (trans _ _ _ h5 h7)))
      b (trans _ _ _ h2 (trans _ _ _ h3 (trans _ _ _ h5 h7)))
      c (trans _ _ _ h4 (trans _ _ _ h5 h7))
      d (trans _ _ _ h6 h7) e h8
  · intro h z
    apply (boxModel2869 A P f z).mpr
    intro a _ b _ c _ d _ e _
    exact h a b c d e

theorem guardEquivBox2869 {g:Nat→Nat}(G:StandardGraph g)(A:Arithmetic.{0})(P:ModelsPA A):
    (∀z,feval A (qEnv2869 A z) (box2869 (majorantMatrix2837 G pureSigma2Matrix2813)))↔
      feval A (fun _=>A.zero) (majorantGuard2837 G pureSigma2Matrix2813):=by
  rw [boxAll2869 A P]
  rfl

theorem literalFiniteGuardCriterion2869:
    (∃q:DFormula,Nonempty (Bounded q) ∧ (∀z:Nat,feval StandardNat (qEnv2869 StandardNat z) q) ∧
      ∀(A:Arithmetic.{0})(P:ModelsPA A),
        (∀z,feval A (qEnv2869 A z) q)→¬feval A (fun _=>A.zero) PA_TDec)↔
    (∃(g:Nat→Nat)(G:StandardGraph g),ModelTotal G ∧
      ∀e d:Nat,∃k≤g (Nat.pair e d),codedWitness2829 k (e,d)):=by
  constructor
  · rintro ⟨q,⟨hq⟩,truth,imp⟩
    exact guardExtract2869 q hq truth imp
  · rintro ⟨g,G,hG,correct⟩
    refine ⟨box2869 (majorantMatrix2837 G pureSigma2Matrix2813),
      ⟨boxBounded2869 (majorantBounded2837 G matrixBound2813)⟩,?_,?_⟩
    · exact (guardEquivBox2869 G StandardNat StandardNat_PA).mpr
        ((majorantGuardStandard2837 G _).mpr correct)
    · intro A P hq
      exact majorantGuardImpliesNegative2837 A P G hG _
        ((guardEquivBox2869 G A P).mp hq)

#print axioms boxModel2869
#print axioms boxAll2869
#print axioms guardEquivBox2869
#print axioms literalFiniteGuardCriterion2869
end ATG.PAResearch.L2781
