import StandardDense2645
namespace ATG.PAResearch.L2645
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2621 ATG.PAResearch.L2637Core
open Arithmetic (feval push)
set_option maxHeartbeats 1000000

-- Literal graph argument context. In the guarded universal formula the
-- two quantified arguments are followed by constant-zero tail.
def closedPair (A:Arithmetic) (B K:A.α):A.Env:=push B (push K (fun _=>A.zero))
def pairTail : TS
  | 0=>.var 0
  | _=>.var 1

theorem pairTail_exact (A:Arithmetic) (B K:A.α):
    Arithmetic.envT A (closedPair A B K) pairTail=graphEnv A B K:=by
  funext i;cases i <;> rfl

-- Composes actual Σ1 certificates for a candidate graph and the
-- complement of a tested coverage relation, at the same two arguments.
def failedGraph {f c:DFormula} (sf:ATG.PAResearch.L2621.Sigma f)
    (sc:ATG.PAResearch.L2621.Sigma (.neg c)):
    ATG.PAResearch.L2621.Sigma (dand (substF pairTail f) (.neg (substF pairTail c))) :=
  sigma_and (sigma_subst pairTail sf) (sigma_subst pairTail sc)

theorem failedGraph_exact {f c:DFormula} (sf:ATG.PAResearch.L2621.Sigma f)
    (sc:ATG.PAResearch.L2621.Sigma (.neg c)) (A:Arithmetic.{0}) (P:ModelsPA A) (B K:A.α):
    (∃w,feval A (push w (closedPair A B K)) (failedGraph sf sc).matrix) ↔
    feval A (graphEnv A B K) f ∧ ¬feval A (graphEnv A B K) c:=by
  rw [←(failedGraph sf sc).exact A P]
  simp only [Arithmetic.dand_eval, Arithmetic.feval, Arithmetic.substF_eval,pairTail_exact]

-- Pure literal Pi1 sentence. Its matrix is actual bounded arithmetic
-- generated from the two supplied pure Σ1 witnesses.
def guardMatrix {f c:DFormula} (sf:ATG.PAResearch.L2621.Sigma f)
    (sc:ATG.PAResearch.L2621.Sigma (.neg c)):DFormula :=
  .neg (failedGraph sf sc).matrix

noncomputable def guardLiteral {f c:DFormula} (sf:ATG.PAResearch.L2621.Sigma f)
    (sc:ATG.PAResearch.L2621.Sigma (.neg c)):LiteralBounded (guardMatrix sf sc):=
  .neg (normalizeBounded (failedGraph sf sc).bounded)

def guardSentence {f c:DFormula} (sf:ATG.PAResearch.L2621.Sigma f)
    (sc:ATG.PAResearch.L2621.Sigma (.neg c)):DFormula :=
  .all (.all (.all (guardMatrix sf sc)))

theorem guard_exact {f c:DFormula} (sf:ATG.PAResearch.L2621.Sigma f)
    (sc:ATG.PAResearch.L2621.Sigma (.neg c)) (A:Arithmetic.{0}) (P:ModelsPA A):
    feval A (fun _=>A.zero) (guardSentence sf sc) ↔
      ∀K B,feval A (graphEnv A B K) f→feval A (graphEnv A B K) c:=by
  classical
  change (∀k b w:A.α,¬feval A (push w (closedPair A b k)) (failedGraph sf sc).matrix)↔_
  constructor
  · intro h K B hg
    by_cases hc:feval A (graphEnv A B K) c
    · exact hc
    · obtain ⟨w,hw⟩:=(failedGraph_exact sf sc A P B K).mpr ⟨hg,hc⟩
      exact False.elim (h K B w hw)
  · intro h K B w hw
    obtain ⟨hg,hc⟩:=(failedGraph_exact sf sc A P B K).mp ⟨w,hw⟩
    exact hc (h K B hg)

-- This is an actual all-PA theorem for arbitrary literal coverage
-- predicates with Σ1-certified complement, not a native Bad instantiation.
theorem dense_guard_forced_failure {c:DFormula} (sc:ATG.PAResearch.L2621.Sigma (.neg c))
    (a b:Nat) (A:Arithmetic.{0}) (P:ModelsPA A)
    (hfail:¬∀K,∃B,feval A (graphEnv A B K) c):
    ¬feval A (fun _=>A.zero) (guardSentence (denseGraphSigma a b) sc):=by
  intro hg
  apply hfail
  intro K
  obtain ⟨B,hgB,_⟩:=denseGraph_total a b A P K
  exact ⟨B,(guard_exact (denseGraphSigma a b) sc A P).mp hg K B hgB⟩

theorem dense_guard_standard_true {c:DFormula} (sc:ATG.PAResearch.L2621.Sigma (.neg c))
    (a b:Nat) (hc:∀K:Nat,feval StandardNat (graphEnv StandardNat ((2:Nat)^(2^(a*K+b)+1)) K) c):
    feval StandardNat (fun _=>(0:Nat)) (guardSentence (denseGraphSigma a b) sc):=by
  apply (guard_exact (denseGraphSigma a b) sc StandardNat StandardNat_PA).mpr
  intro K B hg
  rw [(denseGraph_standard a b B K).mp hg]
  exact hc K

#print axioms failedGraph_exact
#print axioms guardLiteral
#print axioms guard_exact
#print axioms dense_guard_forced_failure
#print axioms dense_guard_standard_true
end ATG.PAResearch.L2645
