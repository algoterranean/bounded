import FloorWatch3527
import BlockLiteral3356
import FiniteFormula2981
namespace ATG.PAResearch.ROOT3535
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3321
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.L2781
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval beta)
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => ATG.PAResearch.NativeDynamic2957.num M

noncomputable def roundCost3535(x y:A.α):A.α:=
 A.add (A.add (A.mul (N 3) x) (A.mul (N 3) y)) (N 5)

-- Native divider's measured 3x+3y+5 cost fits the potential
-- 9x-9y+5 for an arbitrary (possibly nonstandard) quotient.
include P in
theorem roundPotential3535(x m y r:A.α)(hm:leP A (N 2) m)(hd:DivRel A x m y r):
 leP A (A.add (roundCost3535 A P x y) (A.mul (N 9) y))
 (A.add (A.mul (N 9) x) (N 5)):=by
 have h2:leP A (A.mul (N 2) y) x:=by
   have h:=mul_mono_left A C _ _ y hm
   rw [mul_comm A C y (N 2),mul_comm A C y m] at h
   exact le_trans A C _ _ _ h (div_bound A C _ _ _ _ hd).1
 have h6:=mul_mono_left A C _ _ (N 6) h2
 rw [←mul_assoc A C,←numMul2981 A P] at h6
 have he:A.add (A.mul (N 3) y) (A.mul (N 9) y)=A.mul (N 12) y:=by
   rw [←add_mul A C,←numAdd2973 A P]
 have hx:A.add (A.mul (N 3) x) (A.mul (N 6) x)=A.mul (N 9) x:=by
   rw [←add_mul A C,←numAdd2973 A P]
 unfold roundCost3535
 rw [add_assoc A C (A.add (A.mul (N 3) x) (A.mul (N 3) y)),add_comm A C (N 5) (A.mul (N 9) y),←add_assoc A C (A.add (A.mul (N 3) x) (A.mul (N 3) y)),add_assoc A C (A.mul (N 3) x) (A.mul (N 3) y),he,←hx]
 exact add_mono₂ A P _ _ _ _ (add_mono_left A C _ _ _ h6) (le_refl A C _)

-- Literal PA induction on the two represented histories of remaining
-- unary count and elapsed time. No external standard-length iteration.
def budgetD3535:DFormula:=
 .imp (dle (.var 0) (.var 1))
 (.ex (.ex (dand (dbeta (.var 4) (.var 5) (.var 2) (.var 0))
   (dand (dbeta (.var 6) (.var 7) (.var 2) (.var 1))
      (dle (.add (.var 1) (.mul (coeffT3356 9) (.var 0)))
           (.add (.mul (coeffT3356 9) (.var 8)) (.mul (coeffT3356 5) (.var 2))))))))
def budgetEnv3535(h a b c d x:A.α):A.Env:=
 fun i=>match i with |0=>h|1=>a|2=>b|3=>c|4=>d|_=>x

include P in
theorem budgetExact3535(k h a b c d x:A.α):
 feval E (Arithmetic.push k (budgetEnv3535 A h a b c d x)) budgetD3535↔
 (leP A k h→leP A (A.add (beta E c d k) (A.mul (N 9) (beta E a b k)))
    (A.add (A.mul (N 9) x) (A.mul (N 5) k))):=by
 unfold budgetD3535
 change (feval E _ (dle _ _)→∃t q:A.α,feval E
    (Arithmetic.push q (Arithmetic.push t (Arithmetic.push k (budgetEnv3535 A h a b c d x)))) (dand _ _))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 constructor
 · rintro ⟨t,q,hq⟩
   rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H] at hq
   simp only [coeffTExact3356 A P,Arithmetic.teval] at hq
   change q=beta E a b k ∧ t=beta E c d k ∧
     leP A (A.add t (A.mul (N 9) q)) (A.add (A.mul (N 9) x) (A.mul (N 5) k)) at hq
   rw [←hq.1,←hq.2.1]
   exact hq.2.2
 · intro hh
   refine ⟨beta E c d k,beta E a b k,?_⟩
   rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H]
   simp only [coeffTExact3356 A P,Arithmetic.teval]
   exact ⟨rfl,rfl,hh⟩

include P in
theorem cumulativeRoundBudget3535(h x m a b c d:A.α)(hm:leP A (N 2) m)
 (hx:beta E a b A.zero=x)(ht:beta E c d A.zero=A.zero)
 (step:∀k,ltP A k h→∃r,DivRel A (beta E a b k) m (beta E a b (A.succ k)) r ∧
    leP A (beta E c d (A.succ k)) (A.add (beta E c d k) (roundCost3535 A P (beta E a b k) (beta E a b (A.succ k))))):
 leP A (beta E c d h) (A.add (A.mul (N 9) x) (A.mul (N 5) h)):=by
 let ρ:=budgetEnv3535 A h a b c d x
 have init:feval E (Arithmetic.push A.zero ρ) budgetD3535:=by
   apply (budgetExact3535 A P _ _ _ _ _ _ _).mpr
   intro _
   rw [hx,ht,zero_add A C,(C).mul0,(C).add0]
   exact le_refl A C _
 have next(k:A.α)(hk:feval E (Arithmetic.push k ρ) budgetD3535):
    feval E (Arithmetic.push (A.succ k) ρ) budgetD3535:=by
   apply (budgetExact3535 A P _ _ _ _ _ _ _).mpr
   intro hz
   have hlt:ltP A k h:=(succ_le_lt A C _ _).mp hz
   obtain ⟨r,hd,hcost⟩:=step k hlt
   have hi:=(budgetExact3535 A P _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt)
   have hpot:=roundPotential3535 A P _ _ _ r hm hd
   have hnext:=add_mono₂ A P _ _ _ _ hcost (le_refl A C (A.mul (N 9) (beta E a b (A.succ k))))
   rw [add_assoc A C] at hnext
   have hnext':=le_trans A C _ _ _ hnext (add_mono_left A C _ _ (beta E c d k) hpot)
   rw [←add_assoc A C] at hnext'
   have hfinal:=le_trans A C _ _ _ hnext' (add_mono₂ A P _ _ _ _ hi (le_refl A C (N 5)))
   rw [add_assoc A C,←(C).mulS] at hfinal
   exact hfinal
 have hfinal:=(budgetExact3535 A P _ _ _ _ _ _ _).mp
   (expanded_induction A C budgetD3535 ρ init next h) (le_refl A C _)
 exact le_trans A C _ _ _ (add_ge_left A _ _) hfinal

#print axioms roundPotential3535
#print axioms budgetExact3535
#print axioms cumulativeRoundBudget3535
end ATG.PAResearch.ROOT3535
