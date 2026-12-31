import GrownRead3484
namespace ATG.PAResearch.D3492
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3452 ATG.PAResearch.D3468
open ATG.TwoSorted
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def readBudget3492(cols:A.α):A.α:=
  A.add (A.add (A.add (num M 16) (A.mul (num M 16) cols)) (num M 4)) (gridEnd3452 A P (A.succ cols))

include P in
theorem addBoth3492(a b c d:A.α)(h₁:leP A a b)(h₂:leP A c d):
    leP A (A.add a c) (A.add b d):=by
  apply le_trans A C _ (A.add b c) _
  · rw [add_comm A C a c,add_comm A C b c]
    exact add_mono_left A C _ _ _ h₁
  · exact add_mono_left A C _ _ _ h₂

include P in
theorem readBudgetCap3492(t cols:A.α)(j:Nat)(hj:j<5):
    leP A (A.add (A.add (A.add (A.add t (num M (3*j+4))) (A.mul (num M 16) cols)) (num M 4)) (gridEnd3452 A P (A.succ cols)))
      (A.add t (readBudget3492 A P cols)):=by
  unfold readBudget3492
  have h:=numMono2965 A P (3*j+4) 16 (by omega)
  simp only [add_assoc A C]
  exact addBoth3492 A P _ _ _ _ (le_refl A C t) (addBoth3492 A P _ _ _ _ h (le_refl A C _))

include P in
theorem readBudgetEnd3492(t cols col:A.α)(j:Nat)(hj:j<5)(hc:ltP A col cols):
    leP A (A.add (A.add (A.add (A.add t (num M (3*j+4))) (A.mul (num M 16) col)) (num M 4)) (A.succ (gridPos3452 A P col j 0)))
      (A.add t (readBudget3492 A P cols)):=by
  have hm:=mul_mono_left A C col cols (num M 16) (lt_le A _ _ hc)
  have hp:leP A (A.succ (gridPos3452 A P col j 0)) (gridEnd3452 A P (A.succ cols)):=by
    apply (succ_le_lt A C _ _).mpr
    exact (gridPosBound3452 A P col (A.succ cols) j 0 (lt_trans A C _ _ _ hc (lt_self_succ A C cols)) hj (by decide)).2
  apply le_trans A C _ _ _ _ (readBudgetCap3492 A P t cols j hj)
  apply addBoth3492 A P _ _ _ _ _ hp
  apply addBoth3492 A P _ _ _ _ _ (le_refl A C _)
  exact addBoth3492 A P _ _ _ _ (le_refl A C _) hm

#print axioms addBoth3492
#print axioms readBudgetCap3492
#print axioms readBudgetEnd3492
end ATG.PAResearch.D3492
