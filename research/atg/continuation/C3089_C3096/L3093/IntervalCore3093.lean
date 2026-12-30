import PrefixSum3093
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L3093
open Arithmetic (feval beta push)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "I" => expanded_induction A C

-- Internal recurrence interval: a constant addend on an arbitrary
-- PA-model interval advances the beta sum by d*v. This is literal
-- guarded induction, not induction over external Nat.
def intervalEqD3093:DFormula:=
  .imp (dle (.var 0) (.var 3))
    (dbeta (.var 1) (.var 2) (.add (.var 4) (.var 0)) (.add (.var 5) (.mul (.var 6) (.var 0))))
def intervalEnv3093(u v d t z w:A.α):A.Env:=
  push u (push v (push d (push t (push z (fun _=>w)))))
include P in
theorem intervalEqEval3093(k u v d t z w:A.α):
    feval E (push k (intervalEnv3093 A u v d t z w)) intervalEqD3093↔
      (leP A k d→A.add z (A.mul w k)=beta E u v (A.add t k)):=by
  unfold intervalEqD3093
  change (feval E _ (dle _ _)→feval E _ (dbeta _ _ _ _))↔_
  rw [Arithmetic.dle_eval E H,Arithmetic.dbeta_eval E H]
  rfl

include P in
theorem countAffineInterval3093(u v d t w:A.α)
    (hstep:∀k,ltP A k d→beta E u v (A.succ (A.add t k))=A.add (beta E u v (A.add t k)) w):
    beta E u v (A.add t d)=A.add (beta E u v t) (A.mul w d):=by
  let z:=beta E u v t
  let ρ:=intervalEnv3093 A u v d t z w
  have h0:feval E (push A.zero ρ) intervalEqD3093:=by
    apply (intervalEqEval3093 A P _ _ _ _ _ _ _).mpr
    intro _
    rw [(C).mul0,(C).add0,(C).add0]
  have hs(k:A.α)(hk:feval E (push k ρ) intervalEqD3093):feval E (push (A.succ k) ρ) intervalEqD3093:=by
    apply (intervalEqEval3093 A P _ _ _ _ _ _ _).mpr
    intro h
    have hlt:ltP A k d:=(succ_le_lt A C _ _).mp h
    have he:= (intervalEqEval3093 A P _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt)
    rw [(C).mulS,←add_assoc A C,he,(C).addS,hstep k hlt]
  exact ((intervalEqEval3093 A P _ _ _ _ _ _ _).mp (I intervalEqD3093 ρ h0 hs d) (le_refl A C _)).symm


#print axioms intervalEqEval3093
#print axioms countAffineInterval3093
end ATG.PAResearch.L2781
