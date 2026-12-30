import ExactProof2837
import GraphModelBase2701
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701
open Arithmetic (feval push)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

include P in
theorem sq_ge2837 (x:A.α):leP A x (sq A x):=by
  by_cases hz:x=A.zero
  · subst x;exact zero_le A C _
  · have hp:ltP A A.zero x:=by
      rcases (le_lt_or_eq A C A.zero x).mp (zero_le A C x) with hh|hh
      · exact hh
      · exact False.elim (hz hh.symm)
    have h1:leP A (A.succ A.zero) x:=(succ_le_lt A C _ _).mpr hp
    have hm:=mul_mono_left A C (A.succ A.zero) x x h1
    rw [mul_one A C x] at hm
    exact hm

include P in
theorem pair_ge2837 (z w:A.α):leP A z (pairVal A z w)∧leP A w (pairVal A z w):=by
  classical
  unfold pairVal
  split
  · exact ⟨add_ge_right A C _ _,le_trans A C _ _ _ (sq_ge2837 A P w) (add_ge_left A _ _)⟩
  · exact ⟨le_trans A C _ _ _ (add_ge_right A C _ _) (add_ge_left A _ _),add_ge_right A C _ _⟩

def pairAtBound2837 (a b n:PATerm):Bounded (pairAt a b n):=
  .or (.and (.lt _ _) (.eq _ _)) (.and (.neg (.lt _ _)) (.eq _ _))

-- Same literal relation, but both pair-decoded witnesses explicitly
-- bounded by k+1; no unbounded existential remains.
def boundedCodedFormula2837 (f:DFormula):DFormula:=
  dexBelow (.succ (.var 0)) (dexBelow (.succ (.var 1))
    (dand (pairAt (.var 1) (.var 0) (.var 2)) (.neg (substF codedMap2829 f))))

def codedBounded2837 {f:DFormula}(hf:Bounded f):Bounded (boundedCodedFormula2837 f):=
  .ex _ (.ex _ (.and (pairAtBound2837 _ _ _) (.neg (.subst _ hf))))

include P in
theorem boundedCodedModel2837 (f:DFormula)(k e d:A.α):
    feval A (searchEnv2829 A k e d) (boundedCodedFormula2837 f)↔modelCoded2829 A f k e d:=by
  unfold boundedCodedFormula2837
  rw [pure_dex A P]
  constructor
  · rintro ⟨z,hz,hw⟩
    rw [pure_dex A P] at hw
    obtain ⟨w,_,hf⟩:=hw
    exact (codedFormula_model2829 A f k e d).mp ⟨z,w,hf⟩
  · intro h
    obtain ⟨z,w,hk,hf⟩:=h
    have hpair:=pair_ge2837 A P z w
    rw [←hk] at hpair
    refine ⟨z,?_,?_⟩
    · exact (lt_succ_le A C _ _).mpr hpair.1
    · rw [pure_dex A P]
      refine ⟨w,?_,?_⟩
      · exact (lt_succ_le A C _ _).mpr hpair.2
      · obtain ⟨z',w',hf'⟩:=(codedFormula_model2829 A f k e d).mpr ⟨z,w,hk,hf⟩
        -- Use the actual matrix witness z,w directly, not the
        -- existential witnesses selected by the preceding iff.
        rw [Arithmetic.dand_eval,pairAt_model_value]
        refine ⟨hk,?_⟩
        change ¬feval A _ (substF codedMap2829 f)
        have he:Arithmetic.envT A (push w (push z (searchEnv2829 A k e d))) codedMap2829=
          matrixEnv2829 A e d z w:=by
          funext i;rcases i with _|_|_|_|i <;> rfl
        rw [Arithmetic.substF_eval,he]
        exact hf

-- Bound on the least successful code, in a literal bounded formula.
def boundMap2837:TS:=fun i=>if i=0 then .var 0 else .var (i+1)
def successBelow2837 (f:DFormula):DFormula:=
  dexBelow (.succ (.var 0)) (substF boundMap2837 (boundedCodedFormula2837 f))
def successBelowBound2837 {f:DFormula}(hf:Bounded f):Bounded (successBelow2837 f):=
  .ex _ (.subst _ (codedBounded2837 hf))

include P in
theorem successBelowModel2837 (f:DFormula)(b e d:A.α):
    feval A (searchEnv2829 A b e d) (successBelow2837 f)↔
      ∃k,leP A k b∧modelCoded2829 A f k e d:=by
  unfold successBelow2837
  rw [pure_dex A P]
  have he(k:A.α):Arithmetic.envT A (push k (searchEnv2829 A b e d)) boundMap2837=
      searchEnv2829 A k e d:=by
    funext i;cases i <;> rfl
  simp only [Arithmetic.substF_eval,he,boundedCodedModel2837 A P]
  exact exists_congr (fun k=>and_congr (lt_succ_le A C _ _) Iff.rfl)

#print axioms sq_ge2837
#print axioms pair_ge2837
#print axioms codedBounded2837
#print axioms boundedCodedModel2837
#print axioms successBelowBound2837
#print axioms successBelowModel2837
end ATG.PAResearch.L2781
