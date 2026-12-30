import UniformSchema2853
import BoundedWitness2837
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Arithmetic (feval push)
set_option maxHeartbeats 1000000

def pairSchemaMap2853 : TS:=fun i=>if i<4 then .var i else .zero

def pairSchemaMatrix2853 (f:DFormula):DFormula:=
  dand (pairAt (.var 3) (.var 2) (.var 4)) (.neg (substF pairSchemaMap2853 f))
def pairSchema2853 (f:DFormula):DFormula:=
  .ex (.ex (.ex (.ex (pairSchemaMatrix2853 f))))

def pairSchemaBound2853 {f:DFormula}(hf:Bounded f):ExBounded2813 (pairSchema2853 f):=
  .ex (.ex (.ex (.ex (.base (.and (pairAtBound2837 _ _ _) (.neg (.subst _ hf)))))))

theorem pairSchemaModel2853 (A:Arithmetic.{0})(f:DFormula)(ρ:A.Env)(n:A.α):
    feval A (push n ρ) (pairSchema2853 f)↔
    ∃e d z w,n=pairVal A e d∧¬feval A (matrixEnv2829 A e d z w) f:=by
  change (∃e d z w,feval A (push w (push z (push d (push e (push n ρ))))) (dand _ _))↔_
  have he(e d z w:A.α):
      Arithmetic.envT A (push w (push z (push d (push e (push n ρ))))) pairSchemaMap2853=
        matrixEnv2829 A e d z w:=by
    funext i
    rcases i with _|_|_|_|i <;> rfl
  constructor
  · rintro ⟨e,d,z,w,h⟩
    rw [Arithmetic.dand_eval,pairAt_model_value] at h
    have hf:=h.2
    change ¬feval A _ (substF pairSchemaMap2853 f) at hf
    rw [Arithmetic.substF_eval,he] at hf
    exact ⟨e,d,z,w,h.1,hf⟩
  · rintro ⟨e,d,z,w,hn,hf⟩
    refine ⟨e,d,z,w,?_⟩
    rw [Arithmetic.dand_eval,pairAt_model_value]
    refine ⟨hn,?_⟩
    change ¬feval A _ (substF pairSchemaMap2853 f)
    rw [Arithmetic.substF_eval,he]
    exact hf

theorem pairSchemaTotal2853 (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ (.all (pairSchema2853 pureSigma2Matrix2813))↔¬feval A (fun _=>A.zero) PA_TDec:=by
  rw [←counterexampleTotalExact2821 A P]
  constructor
  · intro h e d
    obtain ⟨e',d',z,w,hn,hf⟩:=(pairSchemaModel2853 A _ ρ (pairVal A e d)).mp (h (pairVal A e d))
    have hu:=congrArg (unpairVal A P) hn
    rw [unpair_pairVal,unpair_pairVal] at hu
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj hu
    exact ⟨z,w,hf⟩
  · intro h n
    let e:=(unpairVal A P n).1
    let d:=(unpairVal A P n).2
    obtain ⟨z,w,hf⟩:=h e d
    exact (pairSchemaModel2853 A _ ρ n).mpr ⟨e,d,z,w,(pair_unpairVal A P n).symm,hf⟩

#print axioms pairSchemaBound2853
#print axioms pairSchemaModel2853
#print axioms pairSchemaTotal2853
end ATG.PAResearch.L2781
