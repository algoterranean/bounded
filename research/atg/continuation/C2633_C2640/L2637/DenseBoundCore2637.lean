import SigmaPrimitive2621
namespace ATG.PAResearch.L2637Core
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open Arithmetic (feval push teval)
set_option maxHeartbeats 1000000

-- Independent literal finite numeral and canonical 2-argument graph context.
def numeral : Nat→PATerm
  | 0=>.zero
  | n+1=>.succ (numeral n)
def graphEnv (A:Arithmetic) (B K:A.α):A.Env:=push B (fun _=>K)

theorem numeral_const (A:Arithmetic) (ρ η:A.Env) (n:Nat):
    teval A ρ (numeral n)=teval A η (numeral n):=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg A.succ ih

def denseGraph (a b:Nat):DFormula :=
  .ex (dand (powAt (numeral 2) (.add (.mul (numeral a) (.var 2)) (numeral b)) (.var 0))
            (powAt (numeral 2) (.succ (.var 0)) (.var 1)))

def denseGraphSigma (a b:Nat):ATG.PAResearch.L2621.Sigma (denseGraph a b):=
  sigma_ex (sigma_and (sigma_powAt _ _ _) (sigma_powAt _ _ _))

theorem denseGraph_eval (A:Arithmetic.{0}) (P:ModelsPA A) (a b:Nat) (B K:A.α):
    feval A (graphEnv A B K) (denseGraph a b) ↔
      ∃n,PowGraph A P (teval A (fun _=>A.zero) (numeral 2))
          (A.add (A.mul (teval A (fun _=>A.zero) (numeral a)) K)
                        (teval A (fun _=>A.zero) (numeral b))) n ∧
         PowGraph A P (teval A (fun _=>A.zero) (numeral 2)) (A.succ n) B:=by
  unfold denseGraph
  change (∃n,feval A (push n (graphEnv A B K)) (dand _ _))↔_
  apply exists_congr
  intro n
  rw [Arithmetic.dand_eval,powAt_eval A P,powAt_eval A P]
  change (PowGraph A P (teval A (push n (graphEnv A B K)) (numeral 2))
      (A.add (A.mul (teval A (push n (graphEnv A B K)) (numeral a)) K)
                      (teval A (push n (graphEnv A B K)) (numeral b))) n ∧
     PowGraph A P (teval A (push n (graphEnv A B K)) (numeral 2)) (A.succ n) B) ↔ _
  rw [numeral_const A (push n (graphEnv A B K)) (fun _=>A.zero) 2,
      numeral_const A (push n (graphEnv A B K)) (fun _=>A.zero) a,
      numeral_const A (push n (graphEnv A B K)) (fun _=>A.zero) b]

theorem denseGraph_total (a b:Nat) (A:Arithmetic.{0}) (P:ModelsPA A) (K:A.α):
    ∃B,feval A (graphEnv A B K) (denseGraph a b) ∧
      ∀B',feval A (graphEnv A B' K) (denseGraph a b)→B'=B:=by
  let two:=teval A (fun _=>A.zero) (numeral 2)
  let exp:=A.add (A.mul (teval A (fun _=>A.zero) (numeral a)) K) (teval A (fun _=>A.zero) (numeral b))
  obtain ⟨n,hn,hnU⟩:=pow_graph_total_unique A P two exp
  obtain ⟨B,hB,hBU⟩:=pow_graph_total_unique A P two (A.succ n)
  refine ⟨B,(denseGraph_eval A P a b B K).mpr ⟨n,hn,hB⟩,?_⟩
  intro B' h
  obtain ⟨n',hn',hB'⟩:=(denseGraph_eval A P a b B' K).mp h
  have he:n'=n:=hnU n' hn'
  subst n'
  exact hBU B' hB'

#print axioms denseGraphSigma
#print axioms denseGraph_eval
#print axioms denseGraph_total
end ATG.PAResearch.L2637Core
