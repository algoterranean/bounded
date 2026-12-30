import Mathlib.Algebra.Field.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace ATG.StaticSumcheck2606

structure Quad (K : Type) where
  a : K
  b : K
  c : K

def Quad.eval {K : Type} [CommRing K] (p : Quad K) (x : K) : K :=
  p.a + p.b*x + p.c*x*x

def Quad.endSum {K : Type} [CommRing K] (p : Quad K) : K :=
  p.eval 0 + p.eval 1

-- Universal integer-coefficient correction h=e(2X−1)(X−r).
-- No inverse, division or unit condition, even in prime-power rings.
theorem onePointArbitrarySum {K : Type} [CommRing K] (r e : K) :
    ∃ p : Quad K, p.eval r=0 ∧ p.endSum=e := by
  refine ⟨⟨e*r,-e*(2*r+1),2*e⟩,?_,?_⟩
  · simp [Quad.eval]; ring
  · simp [Quad.endSum,Quad.eval]; ring

theorem sharedIntegerCorrection (r e : ℤ) :
    ∃ p : Quad ℤ, p.eval r=0 ∧ p.endSum=e :=
    onePointArbitrarySum r e

theorem noPointArbitrarySum {K : Type} [Field K] (e : K) :
    ∃ p : Quad K, p.endSum=e := by
  refine ⟨⟨0,e,0⟩,?_⟩
  simp [Quad.endSum,Quad.eval]

theorem trueScaleSum {K : Type} [Field K] (a : K) :
    (Quad.mk 0 0 a : Quad K).endSum=a := by simp [Quad.endSum,Quad.eval]

def Quad.add {K : Type} [Field K] (p q : Quad K) : Quad K :=
  ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩

theorem eval_add {K : Type} [Field K] (p q : Quad K) (x : K) :
    (p.add q).eval x=p.eval x+q.eval x := by
  simp [Quad.add,Quad.eval]; ring

theorem endSum_add {K : Type} [Field K] (p q : Quad K) :
    (p.add q).endSum=p.endSum+q.endSum := by
  simp [Quad.endSum,eval_add]; ring

-- If a nonzero parent error is impossible, the node must have at least
-- two distinct forced challenge points.  This statement handles even
-- repeated equal challenge observations by deduplicating the list.
def Forced {K : Type} [Field K] (rs : List K) : Prop :=
  ∀ p : Quad K, (∀ r ∈ rs,p.eval r=0) → p.endSum=0

theorem forced_not_empty {K : Type} [Field K] : ¬ Forced ([] : List K) := by
  intro h
  obtain ⟨p,hp⟩:=noPointArbitrarySum (1:K)
  have ht:=h p (by simp)
  rw [hp] at ht
  exact one_ne_zero ht

theorem forced_not_single {K : Type} [Field K] (r : K) : ¬ Forced [r] := by
  intro h
  obtain ⟨p,he,hp⟩:=onePointArbitrarySum r (1:K)
  have ht:=h p (by simpa using he)
  rw [hp] at ht
  exact one_ne_zero ht

theorem forced_two {K : Type} [Field K] (rs : List K)
    (h : Forced rs) : 2 ≤ rs.length := by
  cases rs with
  | nil => exact False.elim (forced_not_empty h)
  | cons r rs =>
    cases rs with
    | nil => exact False.elim (forced_not_single r h)
    | cons r₂ rs => simp

-- A forcing certificate chooses two disjoint forced subtrees at each
-- level. Their actual complete leaf counts add in the challenge trie.
inductive ForcedLeaves : Nat → Nat → Prop
  | leaf (k : Nat) : 1≤k → ForcedLeaves 0 k
  | step {n a b k : Nat} : ForcedLeaves n a → ForcedLeaves n b →
      a+b≤k → ForcedLeaves (n+1) k

theorem forced_leaf_budget {n k : Nat} (h : ForcedLeaves n k) : 2^n≤k := by
  induction h with
  | leaf k hk => simpa using hk
  | @step n a b k ha hb hab ia ib =>
    rw [Nat.pow_succ]
    omega

theorem under_budget_not_forced {n k : Nat} (h : k<2^n) :
    ¬ ForcedLeaves n k := fun hh=>Nat.not_le_of_gt h (forced_leaf_budget hh)

#print axioms onePointArbitrarySum
#print axioms sharedIntegerCorrection
#print axioms noPointArbitrarySum
#print axioms trueScaleSum
#print axioms eval_add
#print axioms endSum_add
#print axioms forced_not_empty
#print axioms forced_not_single
#print axioms forced_two
#print axioms forced_leaf_budget
#print axioms under_budget_not_forced
end ATG.StaticSumcheck2606
