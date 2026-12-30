import CodedMajorant2861
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Arithmetic (feval push)
set_option maxHeartbeats 1500000

-- If a paired raw cutoff is correct for every positive degree,
-- the actual composed PA-total graph is a correct coded majorant.
theorem rawCorrectToMajorant2861 {g:Nat→Nat}(G:StandardGraph g)(hG:ModelTotal G)
    (hraw:∀e d:Nat,1≤d→∃(z:Nat),z<g (Nat.pair e d)∧NumericBad StandardNat StandardNat_PA e d z):
    ∀e d:Nat,∃k≤composedFun2861 G hG (Nat.pair e d),codedWitness2829 k (e,d):=by
  intro e d
  by_cases hd:1≤d
  · let n:=Nat.pair e d
    let b:=composedFun2861 G hG n
    let ρ:Nat→Nat:=push (A:=StandardNat) n (push b (fun _=>(0:Nat)))
    have h:=((composedGraph2861 G hG).exact ρ).mpr rfl
    obtain ⟨e',d',N,B,hn,hN,hB,hb⟩:=(composedModel2861 G StandardNat G.exact ρ).mp h
    have hn':Nat.pair e d=Nat.pair e' d':=hn.trans (standardPairExact2829 e' d')
    have hp:=congrArg Nat.unpair hn'
    rw [Nat.unpair_pair,Nat.unpair_pair] at hp
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj hp
    have hr:∃(z:Nat),ltP StandardNat z N∧NumericBad StandardNat StandardNat_PA e d z:=by
      obtain ⟨z,hz,hbad⟩:=hraw e d hd
      have hn':N=g (Nat.pair e d):=hN
      exact ⟨z,(std_ltP _ _).mpr (by rwa [hn']),hbad⟩
    have hcover:=((minModel2845 StandardNat StandardNat_PA _ _ _).mp hB).1
    have henv:Arithmetic.envT StandardNat (push B (collectionEnv2845 StandardNat N e d)) collectionMap2845=
      coverEnv2845 StandardNat N B e d:=by
      funext i;rcases i with _|_|_|_|i <;> rfl
    change feval StandardNat _ (substF collectionMap2845 (coverD2845 eitherMatrix2845)) at hcover
    rw [Arithmetic.substF_eval,henv] at hcover
    obtain ⟨k,hk,hcw⟩:=rawBoundToCodeBound2845 StandardNat StandardNat_PA e d N B
      ((coverD_model2845 StandardNat StandardNat_PA _ _ _ _ _).mp hcover) hr
    have hbb:b=pairMajorant2845 StandardNat N B:=hb
    rw [←hbb] at hk
    exact ⟨k,(std_le2837 _ _).mp hk,(modelCodedStandard2829 _ _ _).mp hcw⟩
  · have hdz:d=0:=by omega
    subst d
    refine ⟨0,Nat.zero_le _,?_⟩
    change counterexampleRel2821 StandardNat e (0:Nat) (Nat.unpair 0).1 (Nat.unpair 0).2
    apply (counterexampleExact2845 StandardNat StandardNat_PA _ _ _ _).mpr
    exact Or.inl (by change ¬leP StandardNat (1:Nat) (0:Nat);rw [std_le2837];omega)

-- Conditional exclusion of any positive model satisfying this specific
-- true literal guard. Its majorant graph is proven PA-total; the circuit
-- compiler/lower-bound hypotheses enter only standard correctness.
theorem hardCircuitGuard2861 (CircuitSolves:Nat→Nat→Prop)(C n0 a:Nat)
    (hard:∀t≥n0,∀s≤(2^t)^t,¬CircuitSolves (2^t) s)
    (compiler:∀e d:Nat,1≤d→∀t:Nat,n0≤t→
      (∀(z:Nat),z<2^((2^t+2)^a+1)→¬NumericBad StandardNat StandardNat_PA e d z)→
        ∃s,s≤(2^t)^(budget2861 C e d)∧CircuitSolves (2^t) s)
    (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env)(hD:feval A ρ PA_TDec):
    (∀σ:A.Env,¬feval A σ (majorantGuard2837 (composedGraph2861 (horizonGraph2861 C n0 a) (horizonGraphTotal2861 C n0 a)) pureSigma2Matrix2813))∧
    (∀σ:Nat→Nat,feval StandardNat σ (majorantGuard2837 (composedGraph2861 (horizonGraph2861 C n0 a) (horizonGraphTotal2861 C n0 a)) pureSigma2Matrix2813)):=by
  let G:=horizonGraph2861 C n0 a
  let hG:=horizonGraphTotal2861 C n0 a
  have hh:∀e d:Nat,1≤d→∃(z:Nat),z<unaryHorizon2861 C n0 a (Nat.pair e d)∧NumericBad StandardNat StandardNat_PA e d z:=by
    intro e d hd
    rw [unaryHorizon2861,Nat.unpair_pair]
    exact standardRawCutoff2861 CircuitSolves C n0 a hard compiler e d hd
  exact trueMajorantExcludesPositive2837 (composedGraph2861 G hG) (composedGraphTotal2861 G hG)
    (rawCorrectToMajorant2861 G hG hh) A P ρ hD

#print axioms rawCorrectToMajorant2861
#print axioms hardCircuitGuard2861
end ATG.PAResearch.L2781
