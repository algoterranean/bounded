import HardLength2861
import CollectionSearch2845
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701
open Arithmetic (feval push teval)
open Primrec
set_option maxHeartbeats 2000000

def unaryHorizon2861(C n0 a:Nat)(n:Nat):Nat:=
  rawCut2861 C n0 a n.unpair.1 n.unpair.2

theorem unaryHorizonPR2861(C n0 a:Nat):Nat.Primrec (unaryHorizon2861 C n0 a):=
  Primrec.nat_iff.mp ((rawCutPR2861 C n0 a).comp (fst.comp unpair) (snd.comp unpair))

-- PA has an actual total graph for this primitive-recursive horizon.
noncomputable def horizonGraph2861 (C n0 a:Nat):StandardGraph (unaryHorizon2861 C n0 a):=
  Classical.choose (actual_PR_total_graph _ (unaryHorizonPR2861 C n0 a))
theorem horizonGraphTotal2861(C n0 a:Nat):ModelTotal (horizonGraph2861 C n0 a):=
  Classical.choose_spec (actual_PR_total_graph _ (unaryHorizonPR2861 C n0 a))

-- Literal graph that combines raw horizon, least actual both-sign
-- collection bound, and elementary polynomial pairing overhead.
-- Inner environment after four ∃ binds is [B,N,d,e,input,output].
def collectNorm2861:TS:=fun i=>if i<4 then .var i else .zero

def majorantTerm2861 (N B:PATerm):PATerm:=
  let s:=PATerm.add N B
  .add (.add (.mul s s) s) s

def composedMatrix2861 {g:Nat→Nat}(G:StandardGraph g):DFormula:=
  dand (pairAt (.var 3) (.var 2) (.var 4))
    (dand (graphAt G (.var 4) (.var 1))
      (dand (substF collectNorm2861 collectLeastD2845)
        (.eq (.var 5) (majorantTerm2861 (.var 1) (.var 0)))))

def composedD2861 {g:Nat→Nat}(G:StandardGraph g):DFormula:=
  .ex (.ex (.ex (.ex (composedMatrix2861 G))))

def composedSigma2861 {g:Nat→Nat}(G:StandardGraph g):Sigma (composedD2861 G):=
  sigma_ex (sigma_ex (sigma_ex (sigma_ex
    (sigma_and (sigma_of_bounded (pairAtBound2837 _ _ _))
      (sigma_and (graphAt_sigma G _ _)
        (sigma_and (sigma_of_bounded (.subst _ collectLeastBounded2845))
          (sigma_of_bounded (.eq _ _))))))))

theorem composedModel2861 {g:Nat→Nat}(G:StandardGraph g)
    (A:Arithmetic.{0}){h:A.α→A.α}
    (H:∀ρ:A.Env,feval A ρ G.form↔ρ 1=h (ρ 0))(ρ:A.Env):
    feval A ρ (composedD2861 G)↔
    ∃e d N B,ρ 0=pairVal A e d∧N=h (ρ 0)∧
      feval A (push B (collectionEnv2845 A N e d)) collectLeastD2845∧
      ρ 1=pairMajorant2845 A N B:=by
  change (∃e d N B,feval A (push B (push N (push d (push e ρ)))) (composedMatrix2861 G))↔_
  have he(e d N B:A.α):Arithmetic.envT A (push B (push N (push d (push e ρ)))) collectNorm2861=
      push B (collectionEnv2845 A N e d):=by
    funext i;rcases i with _|_|_|_|i <;> rfl
  simp only [composedMatrix2861,Arithmetic.dand_eval,pairAt_model_value,graphAt_model A H,Arithmetic.substF_eval,he]
  rfl

-- Total functionality in every genuine PA model. This does not assume
-- the correctness of the raw-horizon bound, merely its total graph.
theorem composedTotalRel2861 {g:Nat→Nat}(G:StandardGraph g)(hG:ModelTotal G)
    (A:Arithmetic.{0})(P:ModelsPA A):
    ∃F:A.α→A.α,∀ρ:A.Env,feval A ρ (composedD2861 G)↔ρ 1=F (ρ 0):=by
  obtain ⟨h,H⟩:=hG A P
  let e (n:A.α):=(unpairVal A P n).1
  let d (n:A.α):=(unpairVal A P n).2
  let B(n:A.α):=Classical.choose (nativeCollectLeastTotal2845 A P (h n) (e n) (d n))
  let F(n:A.α):=pairMajorant2845 A (h n) (B n)
  have hB(n:A.α):feval A (push (B n) (collectionEnv2845 A (h n) (e n) (d n))) collectLeastD2845:=
    (Classical.choose_spec (nativeCollectLeastTotal2845 A P (h n) (e n) (d n))).1
  refine ⟨F,fun ρ=>?_⟩
  rw [composedModel2861 G A H]
  constructor
  · rintro ⟨e',d',N',B',hn,hN,hb,hy⟩
    have hpair:=congrArg (unpairVal A P) hn
    rw [unpair_pairVal] at hpair
    have he : e (ρ 0)=e':=congrArg Prod.fst hpair
    have hd : d (ρ 0)=d':=congrArg Prod.snd hpair
    subst N';subst e';subst d'
    have hb' : B'=B (ρ 0):=(Classical.choose_spec (nativeCollectLeastTotal2845 A P (h (ρ 0)) (e (ρ 0)) (d (ρ 0)))).2 _ hb
    rw [hb'] at hy
    exact hy
  · intro hy
    exact ⟨e (ρ 0),d (ρ 0),h (ρ 0),B (ρ 0),(pair_unpairVal A P _).symm,rfl,hB _,hy⟩

-- Chosen standard function and exact graph, preserving the actual
-- arithmetic formula. In every PA model its graph is functional.
noncomputable def composedFun2861 {g:Nat→Nat}(G:StandardGraph g)(hG:ModelTotal G):Nat→Nat:=
  Classical.choose (composedTotalRel2861 G hG StandardNat StandardNat_PA)

noncomputable def composedGraph2861 {g:Nat→Nat}(G:StandardGraph g)(hG:ModelTotal G):
    StandardGraph (composedFun2861 G hG) where
  form:=composedD2861 G
  sigma:=composedSigma2861 G
  exact:=Classical.choose_spec (composedTotalRel2861 G hG StandardNat StandardNat_PA)

theorem composedGraphTotal2861 {g:Nat→Nat}(G:StandardGraph g)(hG:ModelTotal G):
    ModelTotal (composedGraph2861 G hG):=
  fun A P=>composedTotalRel2861 G hG A P

#print axioms unaryHorizonPR2861
#print axioms horizonGraphTotal2861
#print axioms composedSigma2861
#print axioms composedModel2861
#print axioms composedTotalRel2861
#print axioms composedGraphTotal2861
end ATG.PAResearch.L2781
