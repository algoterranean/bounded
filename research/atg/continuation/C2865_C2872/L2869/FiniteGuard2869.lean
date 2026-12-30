import HardGuard2861
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Arithmetic (feval push)
set_option maxHeartbeats 2000000

-- q is an arbitrary actual bounded matrix for one true universal guard.
-- Its argument z is the existing first counterexample component.
def qMap2869:TS | 0=>.var 1 | _=>.zero
def qEnv2869 (A:Arithmetic.{0})(z:A.α):A.Env:=push z (fun _=>A.zero)
def mixed2869 (f q:DFormula):DFormula:=dand f (substF qMap2869 q)
def mixedBound2869 {f q:DFormula}(hf:Bounded f)(hq:Bounded q):Bounded (mixed2869 f q):=.and hf (.subst _ hq)

theorem mixedModel2869 (A:Arithmetic.{0})(f q:DFormula)(e d z w:A.α):
    feval A (matrixEnv2829 A e d z w) (mixed2869 f q)↔
      feval A (matrixEnv2829 A e d z w) f ∧feval A (qEnv2869 A z) q:=by
  have he:Arithmetic.envT A (matrixEnv2829 A e d z w) qMap2869=qEnv2869 A z:=by
    funext i;cases i <;> rfl
  simp only [mixed2869,Arithmetic.dand_eval,Arithmetic.substF_eval,he]

theorem mixedTotal2869(q:DFormula)
    (imp:∀(A:Arithmetic.{0})(P:ModelsPA A),
      (∀z,feval A (qEnv2869 A z) q)→¬feval A (fun _=>A.zero) PA_TDec)
    (A:Arithmetic.{0})(P:ModelsPA A)(e d:A.α):
    ∃k,modelCoded2829 A (mixed2869 pureSigma2Matrix2813 q) k e d:=by
  by_cases h:∀z,feval A (qEnv2869 A z) q
  · obtain ⟨z,w,hw⟩:= (counterexampleTotalExact2821 A P).mpr (imp A P h) e d
    refine ⟨pairVal A z w,z,w,rfl,?_⟩
    intro hi
    exact hw ((mixedModel2869 A _ _ _ _ _ _).mp hi).1
  · push_neg at h
    obtain ⟨z,hz⟩:=h
    refine ⟨pairVal A z A.zero,z,A.zero,rfl,?_⟩
    intro hi
    exact hz ((mixedModel2869 A _ _ _ _ _ _).mp hi).2

-- If true in standard arithmetic, the mixed predicate adds no standard
-- counterexample, irrespective of nonstandard guard-failure searches.
theorem mixedStandard2869(q:DFormula)(hq:∀z:Nat,feval StandardNat (qEnv2869 StandardNat z) q)
    (k e d:Nat):
    modelCoded2829 StandardNat (mixed2869 pureSigma2Matrix2813 q) k e d↔codedWitness2829 k (e,d):=by
  rw [←modelCodedStandard2829]
  unfold modelCoded2829
  constructor
  · rintro ⟨z,w,hk,h⟩
    refine ⟨z,w,hk,?_⟩
    intro hf
    exact h ((mixedModel2869 StandardNat _ _ _ _ _ _).mpr ⟨hf,hq z⟩)
  · rintro ⟨z,w,hk,h⟩
    exact ⟨z,w,hk,fun hh=>h ((mixedModel2869 StandardNat _ _ _ _ _ _).mp hh).1⟩

def leastBoundD2869(f:DFormula):DFormula:=
  dand (boundedCodedFormula2837 f)
    (dallBelow (.var 0) (.neg (substF prefixMap2829 (boundedCodedFormula2837 f))))
def leastBounded2869 {f:DFormula}(hf:Bounded f):Bounded (leastBoundD2869 f):=
  .and (codedBounded2837 hf) (.all _ (.neg (.subst _ (codedBounded2837 hf))))

theorem leastBoundModel2869 (A:Arithmetic.{0})(P:ModelsPA A)(f:DFormula)(k e d:A.α):
    feval A (searchEnv2829 A k e d) (leastBoundD2869 f)↔
    feval A (searchEnv2829 A k e d) (leastFormula2829 f):=by
  rw [leastFormula_model2829 A P]
  unfold leastBoundD2869
  rw [Arithmetic.dand_eval,boundedCodedModel2837 A P,pure_dall A P]
  have he(j:A.α):Arithmetic.envT A (push j (searchEnv2829 A k e d)) prefixMap2829=searchEnv2829 A j e d:=by
    funext i;cases i <;> rfl
  simp only [Arithmetic.feval,Arithmetic.substF_eval,he,boundedCodedModel2837 A P]
  rfl

#print axioms mixedModel2869
#print axioms mixedTotal2869
#print axioms mixedStandard2869
#print axioms leastBoundModel2869
end ATG.PAResearch.L2781
