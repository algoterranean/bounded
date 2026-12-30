import NativeCompact2893
import UniformExplicit2901
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open ATG.PAResearch.L2669
open Arithmetic (feval teval push)
open Primrec
set_option maxHeartbeats 1500000

-- Actual pure arithmetic total function sentence with one free input.
def graphWitness2909 {g:Nat→Nat}(G:StandardGraph g):DFormula:=
  .ex (graphAt G (.var 1) (.var 0))
def graphWitnessSigma2909 {g:Nat→Nat}(G:StandardGraph g):Sigma (graphWitness2909 G):=
  sigma_ex (graphAt_sigma G _ _)
theorem graphWitnessModel2909{g:Nat→Nat}(G:StandardGraph g)
    (A:Arithmetic.{0}){h:A.α→A.α}
    (H:∀ρ:A.Env,feval A ρ G.form↔ρ 1=h (ρ 0))(ρ:A.Env):
    feval A ρ (graphWitness2909 G)↔∃z:A.α,z=h (ρ 0):=by
  change (∃z,feval A (push z ρ) (graphAt G (.var 1) (.var 0)))↔_
  simp only [graphAt_model A H]
  rfl

theorem graphWitnessTotal2909(hc:HilbertComplete2805){g:Nat→Nat}
    (G:StandardGraph g)(hG:ModelTotal G):
    Nonempty (HilbertPA (.all (graphWitness2909 G))):=by
  apply hc
  intro A P ρ n
  obtain ⟨h,H⟩:=hG A P
  exact (graphWitnessModel2909 G A H (push n ρ)).mpr ⟨h n,rfl⟩

-- For EVERY genuine PA-provably-total graph, one fixed proof gives
-- linear-weight witnesses-exist proofs for all compact inputs.
theorem graphCompactShort2909(hc:HilbertComplete2805){g:Nat→Nat}
    (G:StandardGraph g)(hG:ModelTotal G):
    ∃C:Nat,∀bs:List Bool,∃p:HilbertPA (compactInstance2893 (graphWitness2909 G) bs),
      hilbertWeight2885 p≤C*(bs.length+1):=by
  obtain ⟨q⟩:=graphWitnessTotal2909 hc G hG
  obtain ⟨C,hC⟩:=genericLinear2885 (graphWitness2909 G) q
  exact ⟨C,fun bs=>⟨compactProof2885 _ q bs,hC bs⟩⟩

-- The actual witness outer existential (not proof code) preserves the
-- exact numerical graph. This is the valid output witness, regardless
-- of the internal existential witnesses of G.form.
theorem compactOutputExact2909{g:Nat→Nat}(G:StandardGraph g)(bs:List Bool)(y:Nat):
    feval StandardNat (push y (push (bitsValue2885 bs) (fun _=>(0:Nat))))
      (graphAt G (.var 1) (.var 0))↔y=g (bitsValue2885 bs):=
  graphAt_model StandardNat G.exact _ _ _

theorem onesValue2909(l:Nat):bitsValue2885 (List.replicate l true)+1=2^l:=by
  induction l with
  | zero=>rfl
  | succ l ih=>
    rw [List.replicate_succ,bitsValue2885,Nat.pow_succ]
    change 2*bitsValue2885 (List.replicate l true)+1+1=2^l*2
    omega

theorem expPR2909:Nat.Primrec (fun n:Nat=>2^n):=
  Primrec.nat_iff.mp ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (const 2) Primrec.id)

-- Explicit exponential output proof/witness separation in the same
-- HilbertPA grammar used for the compact SAT-failure target.
theorem expWitnessScale2909(hc:HilbertComplete2805):
    ∃(G:StandardGraph (fun n:Nat=>2^n))(C:Nat),
      (∀l:Nat,∃p:HilbertPA (compactInstance2893 (graphWitness2909 G) (List.replicate l true)),
        hilbertWeight2885 p≤C*(l+1))∧
      (∀l y:Nat,feval StandardNat (push y (push (bitsValue2885 (List.replicate l true)) (fun _=>(0:Nat))))
        (graphAt G (.var 1) (.var 0))→y=2^(2^l-1)):=by
  obtain ⟨G,hG⟩:=actual_PR_total_graph _ expPR2909
  obtain ⟨C,hC⟩:=graphCompactShort2909 hc G hG
  refine ⟨G,C,?_,?_⟩
  · intro l
    simpa using hC (List.replicate l true)
  · intro l y hy
    have hh:bitsValue2885 (List.replicate l true)=2^l-1:=by have h:=onesValue2909 l;omega
    have hy':y=2^(bitsValue2885 (List.replicate l true)):=(compactOutputExact2909 G _ y).mp hy
    rw [hh] at hy'
    exact hy'

#print axioms graphWitnessModel2909
#print axioms graphWitnessTotal2909
#print axioms graphCompactShort2909
#print axioms compactOutputExact2909
#print axioms onesValue2909
#print axioms expPR2909
#print axioms expWitnessScale2909
end ATG.PAResearch.L2781
