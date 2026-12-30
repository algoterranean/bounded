import FiniteGuard2869
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Arithmetic (feval push)
set_option maxHeartbeats 2000000

def leastGraphMap2869:TS | 0=>.var 3 | 1=>.var 1 | 2=>.var 0 | _=>.zero
def leastGraphD2869(f:DFormula):DFormula:=
  .ex (.ex (dand (pairAt (.var 1) (.var 0) (.var 2))
    (substF leastGraphMap2869 (leastBoundD2869 f))))
def leastGraphSigma2869 {f:DFormula}(hf:Bounded f):Sigma (leastGraphD2869 f):=
  sigma_ex (sigma_ex (sigma_of_bounded (.and (pairAtBound2837 _ _ _) (.subst _ (leastBounded2869 hf)))))

theorem leastGraphModel2869(A:Arithmetic.{0})(P:ModelsPA A)(f:DFormula)(ρ:A.Env):
    feval A ρ (leastGraphD2869 f)↔
      ∃e d,ρ 0=pairVal A e d∧feval A (searchEnv2829 A (ρ 1) e d) (leastFormula2829 f):=by
  change (∃e d,feval A (push d (push e ρ)) (dand _ _))↔_
  have he(e d:A.α):Arithmetic.envT A (push d (push e ρ)) leastGraphMap2869 =
    searchEnv2829 A (ρ 1) e d:=by
    funext i;rcases i with _|_|_|i <;> rfl
  simp only [Arithmetic.dand_eval,pairAt_model_value,Arithmetic.substF_eval,he,leastBoundModel2869 A P]
  rfl

theorem leastTotalRel2869(f:DFormula)
    (T:∀(A:Arithmetic.{0})(P:ModelsPA A)(e d:A.α),∃k,modelCoded2829 A f k e d)
    (A:Arithmetic.{0})(P:ModelsPA A):
    ∃g:A.α→A.α,∀ρ:A.Env,feval A ρ (leastGraphD2869 f)↔ρ 1=g (ρ 0):=by
  let e(n:A.α):=(unpairVal A P n).1
  let d(n:A.α):=(unpairVal A P n).2
  let g(n:A.α):=Classical.choose (leastModelExists2829 A P f (e n) (d n) (T A P (e n) (d n)))
  have hg(n:A.α):feval A (searchEnv2829 A (g n) (e n) (d n)) (leastFormula2829 f):=
    Classical.choose_spec (leastModelExists2829 A P f (e n) (d n) (T A P (e n) (d n)))
  refine ⟨g,fun ρ=>?_⟩
  rw [leastGraphModel2869 A P]
  constructor
  · rintro ⟨e',d',hn,h⟩
    have hp:=congrArg (unpairVal A P) hn
    rw [unpair_pairVal] at hp
    have he:e (ρ 0)=e':=congrArg Prod.fst hp
    have hd:d (ρ 0)=d':=congrArg Prod.snd hp
    subst e';subst d'
    exact leastModelUnique2829 A P f _ _ _ _ h (hg _)
  · intro h
    refine ⟨e (ρ 0),d (ρ 0),(pair_unpairVal A P _).symm,?_⟩
    rw [h];exact hg _

noncomputable def leastFun2869(f:DFormula)
    (T:∀(A:Arithmetic.{0})(P:ModelsPA A)(e d:A.α),∃k,modelCoded2829 A f k e d):Nat→Nat:=
  Classical.choose (leastTotalRel2869 f T StandardNat StandardNat_PA)
noncomputable def leastGraph2869(f:DFormula)(hf:Bounded f)
    (T:∀(A:Arithmetic.{0})(P:ModelsPA A)(e d:A.α),∃k,modelCoded2829 A f k e d):
    StandardGraph (leastFun2869 f T) where
  form:=leastGraphD2869 f
  sigma:=leastGraphSigma2869 hf
  exact:=Classical.choose_spec (leastTotalRel2869 f T StandardNat StandardNat_PA)

theorem leastGraphTotal2869(f:DFormula)(hf:Bounded f)
    (T:∀(A:Arithmetic.{0})(P:ModelsPA A)(e d:A.α),∃k,modelCoded2829 A f k e d):
    ModelTotal (leastGraph2869 f hf T):=
  leastTotalRel2869 f T

-- Explicit finite true guard implication yields a PA-total correct
-- majorant in the exact existing StandardGraph/ModelTotal interface.
theorem guardExtract2869(q:DFormula)(hq:Bounded q)
    (truth:∀z:Nat,feval StandardNat (qEnv2869 StandardNat z) q)
    (imp:∀(A:Arithmetic.{0})(P:ModelsPA A),
      (∀z,feval A (qEnv2869 A z) q)→¬feval A (fun _=>A.zero) PA_TDec):
    ∃(g:Nat→Nat)(G:StandardGraph g),ModelTotal G ∧
      ∀e d:Nat,∃k≤g (Nat.pair e d),codedWitness2829 k (e,d):=by
  let f:=mixed2869 pureSigma2Matrix2813 q
  let T:=mixedTotal2869 q imp
  let hF:=mixedBound2869 matrixBound2813 hq
  let G:=leastGraph2869 f hF T
  refine ⟨_,G,leastGraphTotal2869 f hF T,?_⟩
  intro e d
  let n:=Nat.pair e d
  let k:=leastFun2869 f T n
  let ρ:Nat→Nat:=push (A:=StandardNat) n (push k (fun _=>(0:Nat)))
  have h:= (G.exact ρ).mpr rfl
  obtain ⟨e',d',hp,hk⟩:=(leastGraphModel2869 StandardNat StandardNat_PA f ρ).mp h
  have hn:Nat.pair e d=Nat.pair e' d':=hp.trans (standardPairExact2829 e' d')
  have hh:=congrArg Nat.unpair hn
  rw [Nat.unpair_pair,Nat.unpair_pair] at hh
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj hh
  exact ⟨k,Nat.le_refl _,(mixedStandard2869 q truth _ _ _).mp
    ((leastFormula_model2829 StandardNat StandardNat_PA f k e d).mp hk).1⟩

#print axioms leastGraphModel2869
#print axioms leastTotalRel2869
#print axioms leastGraphTotal2869
#print axioms guardExtract2869
end ATG.PAResearch.L2781
