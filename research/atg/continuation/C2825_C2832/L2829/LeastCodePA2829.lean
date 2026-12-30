import NativeOmega2821
import GraphModelBase2701
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2709 ATG.PAResearch.L2693 ATG.PAResearch.L2701
open Arithmetic (feval push)
set_option maxHeartbeats 2000000

-- General literal predicate matrix in arithmetic with variables [w,z,d,e].
def codedMap2829 : TS
  | 0=>.var 0
  | 1=>.var 1
  | 2=>.var 4
  | 3=>.var 3
  | _=>.zero

def codedFormula2829 (f:DFormula):DFormula:=
  .ex (.ex (dand (pairAt (.var 1) (.var 0) (.var 2)) (.neg (substF codedMap2829 f))))

def searchEnv2829 (A:Arithmetic.{0})(k e d:A.α):A.Env:=
  push k (push e (push d (fun _=>A.zero)))

def matrixEnv2829 (A:Arithmetic.{0})(e d z w:A.α):A.Env:=
  push w (push z (push d (push e (fun _=>A.zero))))

def modelCoded2829 (A:Arithmetic.{0})(f:DFormula)(k e d:A.α):Prop:=
  ∃z w,k=pairVal A z w ∧ ¬feval A (matrixEnv2829 A e d z w) f

theorem codedFormula_model2829 (A:Arithmetic.{0})(f:DFormula)(k e d:A.α):
    feval A (searchEnv2829 A k e d) (codedFormula2829 f)↔modelCoded2829 A f k e d:=by
  change (∃z w,feval A (push w (push z (searchEnv2829 A k e d))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,pairAt_model_value]
  have henv(z w:A.α):Arithmetic.envT A (push w (push z (searchEnv2829 A k e d))) codedMap2829=
      matrixEnv2829 A e d z w:=by
    funext i
    rcases i with _|_|_|_|i <;> rfl
  constructor
  · rintro ⟨z,w,hk,hf⟩
    change ¬feval A _ (substF codedMap2829 f) at hf
    rw [Arithmetic.substF_eval,henv] at hf
    exact ⟨z,w,hk,hf⟩
  · rintro ⟨z,w,hk,hf⟩
    refine ⟨z,w,hk,?_⟩
    change ¬feval A _ (substF codedMap2829 f)
    rw [Arithmetic.substF_eval,henv]
    exact hf

-- Least successful encoded candidate, using literal full PA induction.
def prefixMap2829:TS:=fun i=>if i=0 then .var 0 else .var (i+1)
def prefixFormula2829 (f:DFormula):DFormula:=
  dallBelow (.var 0) (.neg (substF prefixMap2829 (codedFormula2829 f)))

def leastFormula2829(f:DFormula):DFormula:=dand (codedFormula2829 f) (prefixFormula2829 f)

theorem prefixFormula_model2829 (A:Arithmetic.{0})(P:ModelsPA A)
    (f:DFormula)(k e d:A.α):
    feval A (searchEnv2829 A k e d) (prefixFormula2829 f)↔
      ∀j,ltP A j k→¬modelCoded2829 A f j e d:=by
  unfold prefixFormula2829
  rw [pure_dall A P]
  have he (j:A.α):Arithmetic.envT A (push j (searchEnv2829 A k e d)) prefixMap2829=
      searchEnv2829 A j e d:=by
    funext i;cases i <;> rfl
  constructor
  · intro h j hj hb
    have hh:=h j hj
    change ¬feval A _ (substF prefixMap2829 (codedFormula2829 f)) at hh
    rw [Arithmetic.substF_eval,he,codedFormula_model2829] at hh
    exact hh hb
  · intro h j hj
    change ¬feval A _ (substF prefixMap2829 (codedFormula2829 f))
    rw [Arithmetic.substF_eval,he,codedFormula_model2829]
    exact h j hj

theorem leastFormula_model2829 (A:Arithmetic.{0})(P:ModelsPA A)(f:DFormula)(k e d:A.α):
    feval A (searchEnv2829 A k e d) (leastFormula2829 f)↔
      modelCoded2829 A f k e d ∧ ∀j,ltP A j k→¬modelCoded2829 A f j e d:=by
  unfold leastFormula2829
  rw [Arithmetic.dand_eval,codedFormula_model2829,prefixFormula_model2829 A P]

theorem leastModelExists2829 (A:Arithmetic.{0})(P:ModelsPA A)(f:DFormula)(e d:A.α)
    (h:∃k,modelCoded2829 A f k e d):
    ∃k,feval A (searchEnv2829 A k e d) (leastFormula2829 f):=by
  classical
  let C:=core_of_literal_PA A P
  by_contra hn
  have hb:feval A (searchEnv2829 A A.zero e d) (prefixFormula2829 f):=
    (prefixFormula_model2829 A P _ _ _ _).mpr (fun j hj=>False.elim (not_lt_zero A C _ hj))
  have hs(k:A.α)(hk:feval A (searchEnv2829 A k e d) (prefixFormula2829 f)):
      feval A (searchEnv2829 A (A.succ k) e d) (prefixFormula2829 f):=by
    apply (prefixFormula_model2829 A P _ _ _ _).mpr
    intro j hj
    rcases (lt_succ_cases A C _ _).mp hj with hj'|he
    · exact (prefixFormula_model2829 A P _ _ _ _).mp hk j hj'
    · subst j
      intro hc
      exact hn ⟨k,(leastFormula_model2829 A P _ _ _ _).mpr ⟨hc,(prefixFormula_model2829 A P _ _ _ _).mp hk⟩⟩
  obtain ⟨z,hz⟩:=h
  have hprefix:=P.2 (prefixFormula2829 f) (push e (push d (fun _=>A.zero))) hb hs (A.succ z)
  exact (prefixFormula_model2829 A P _ _ _ _).mp hprefix z (lt_self_succ A C _) hz

theorem leastModelUnique2829 (A:Arithmetic.{0})(P:ModelsPA A)(f:DFormula)(e d x y:A.α)
    (hx:feval A (searchEnv2829 A x e d) (leastFormula2829 f))
    (hy:feval A (searchEnv2829 A y e d) (leastFormula2829 f)):x=y:=by
  let C:=core_of_literal_PA A P
  obtain ⟨hx0,hx1⟩:=(leastFormula_model2829 A P _ _ _ _).mp hx
  obtain ⟨hy0,hy1⟩:=(leastFormula_model2829 A P _ _ _ _).mp hy
  exact le_antisymm A C _ _ (not_lt_le A C _ _ (fun h=>hx1 y h hy0))
    (not_lt_le A C _ _ (fun h=>hy1 x h hx0))

-- Actual conventional P≠NP is equivalent in each PA model to literal
-- totality/uniqueness of a minimal coded counterexample witness.
theorem nativeLeastTotalIff2829 (A:Arithmetic.{0})(P:ModelsPA A):
    (∀e d,∃!k,feval A (searchEnv2829 A k e d) (leastFormula2829 pureSigma2Matrix2813))↔
    ¬feval A (fun _=>A.zero) PA_TDec:=by
  rw [←counterexampleTotalExact2821 A P]
  constructor
  · intro h e d
    obtain ⟨k,hk,_⟩:=h e d
    obtain ⟨z,w,_,hw⟩:=((leastFormula_model2829 A P _ _ _ _).mp hk).1
    exact ⟨z,w,hw⟩
  · intro h e d
    obtain ⟨z,w,hw⟩:=h e d
    have hk:∃k,modelCoded2829 A pureSigma2Matrix2813 k e d:=⟨pairVal A z w,z,w,rfl,hw⟩
    obtain ⟨k,hk⟩:=leastModelExists2829 A P _ e d hk
    exact ⟨k,hk,fun j hj=>leastModelUnique2829 A P _ e d j k hj hk⟩

#print axioms codedFormula_model2829
#print axioms prefixFormula_model2829
#print axioms leastFormula_model2829
#print axioms leastModelExists2829
#print axioms leastModelUnique2829
#print axioms nativeLeastTotalIff2829
end ATG.PAResearch.L2781
