import IntervalCore3093
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "I" => expanded_induction A C

-- Guarded literal PA induction for 0/1 increments; both lower and
-- upper interval bounds hold for arbitrary internal d.
def intervalBoundD3093:DFormula:=
  .imp (dle (.var 0) (.var 3))
    (.ex (dand (dbeta (.var 2) (.var 3) (.add (.var 5) (.var 1)) (.var 0))
      (dand (dle (.var 6) (.var 0)) (dle (.var 0) (.add (.var 6) (.var 1))))))
def intervalBoundEnv3093(u v d t z:A.α):A.Env:=
  push u (push v (push d (push t (fun _=>z))))

include P in
theorem intervalBoundEval3093(k u v d t z:A.α):
    feval E (push k (intervalBoundEnv3093 A u v d t z)) intervalBoundD3093↔
      (leP A k d→leP A z (beta E u v (A.add t k))∧leP A (beta E u v (A.add t k)) (A.add z k)):=by
  unfold intervalBoundD3093
  change (feval E _ (dle _ _)→∃y,feval E (push y _) (dand _ _))↔_
  rw [Arithmetic.dle_eval E H]
  constructor
  · intro h hk
    obtain ⟨y,hy⟩:=h hk
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.dle_eval E H,Arithmetic.dle_eval E H] at hy
    obtain ⟨he,hlo,hhi⟩:=hy
    change y=beta E u v (A.add t k) at he
    rw [←he]
    exact ⟨hlo,hhi⟩
  · intro h hk
    refine ⟨beta E u v (A.add t k),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.dle_eval E H,Arithmetic.dle_eval E H]
    exact ⟨rfl,h hk⟩

include P in
theorem countIntervalBound3093(u v d t:A.α)
    (hstep:∀k,ltP A k d→
       beta E u v (A.succ (A.add t k))=beta E u v (A.add t k)∨
       beta E u v (A.succ (A.add t k))=A.succ (beta E u v (A.add t k))):
    leP A (beta E u v t) (beta E u v (A.add t d))∧
      leP A (beta E u v (A.add t d)) (A.add (beta E u v t) d):=by
  let z:=beta E u v t
  let ρ:=intervalBoundEnv3093 A u v d t z
  have h0:feval E (push A.zero ρ) intervalBoundD3093:=by
    apply (intervalBoundEval3093 A P _ _ _ _ _ _).mpr
    intro _
    rw [(C).add0,(C).add0]
    exact ⟨le_refl A C _,le_refl A C _⟩
  have hs(k:A.α)(hk:feval E (push k ρ) intervalBoundD3093):
      feval E (push (A.succ k) ρ) intervalBoundD3093:=by
    apply (intervalBoundEval3093 A P _ _ _ _ _ _).mpr
    intro h
    have hlt:ltP A k d:=(succ_le_lt A C _ _).mp h
    obtain ⟨hl,hu⟩:=(intervalBoundEval3093 A P _ _ _ _ _ _).mp hk (lt_le A _ _ hlt)
    rw [(C).addS]
    rcases hstep k hlt with he|he
    · rw [he]
      exact ⟨hl,le_trans A C _ _ _ hu (by rw [(C).addS];exact lt_le A _ _ (lt_self_succ A C _))⟩
    · rw [he]
      refine ⟨le_trans A C _ _ _ hl (lt_le A _ _ (lt_self_succ A C _)),?_⟩
      obtain ⟨z',hz'⟩:=hu
      exact ⟨z',by rw [succ_add A C,hz',(C).addS]⟩
  exact (intervalBoundEval3093 A P _ _ _ _ _ _).mp (I intervalBoundD3093 ρ h0 hs d) (le_refl A C _)

#print axioms intervalBoundEval3093
#print axioms countIntervalBound3093
end ATG.PAResearch.L2781
