import PaperIIIActualMixedPattern

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms ATGPaperIIICNBareNative
noncomputable section

/-- Universal close introduces all actual free variables, not merely a chosen environment. -/
theorem close_from_all (M:Model) (z:FullFormula)
    (H:∀ n ss,Holds M n ss z) : ∀ n ss,Holds M n ss (universalClose z) := by
  have HS (k:Nat):∀ n ss,Holds M n ss (closeS k z) := by
    induction k with
    | zero=>exact H
    | succ k ih=>exact fun n ss x=>ih n (push x ss)
  have HN (k l:Nat):∀ n ss,Holds M n ss (closeN k (closeS l z)) := by
    induction k with
    | zero=>exact HS l
    | succ k ih=>exact fun n ss x=>ih (push x n) ss
  exact HN _ _

/-- Exact downward implication on every prime-power axis, independent of the
power index. Two different representations of the same rational rate are equivalent. -/
theorem probe_holds_down (M:Model) (HV:Satisfies M V0.Axiom) (p:Nat) (hp:0<p)
    (x y:Probe) (h:x.rate≤y.rate) (n:NEnv M) (ss:SEnv M)
    (H:Holds M n ss (y.sentence p)) : Holds M n ss (x.sentence p) := by
  have hy:∀ n' ss',Holds M n' ss' (pureNativeH (p^(y.k+1)) y.a y.d) := by
    intro n' ss'
    exact universalClose_elim M _ n n' ss ss' H
  have hbase:∀ n' ss',Holds M n' ss' (pureNativeH p y.a y.d) :=
    (pureNative_power M HV p y.k y.a y.d hp).mp hy
  have hcross:x.a*y.d≤y.a*x.d := (rate_le_iff x.den_pos y.den_pos).mp h
  have hx:∀ n' ss',Holds M n' ss' (pureNativeH p x.a x.d) :=
    pureNative_order M HV p x.a x.d y.a y.d hp x.den_pos hcross hbase
  have hx':∀ n' ss',Holds M n' ss' (pureNativeH (p^(x.k+1)) x.a x.d) :=
    (pureNative_power M HV p x.k x.a x.d hp).mpr hx
  exact close_from_all M _ hx' n ss

/-- The previously sufficient finite sign constraints are also necessary.
This verifies the exact finite truth-pattern spectrum, rather than only a large
class of examples, for the chosen modular probe atoms of the actual B theory. -/
theorem mixedCut_finite_pattern_iff (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t b:ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1)
    (hbs:b≤s) (hbt:b≤t) (A₁ B₁ A₂ B₂:Finset Probe) :
    (∃ M:Model.{0,0},Satisfies M (mixedCut p q s t b) ∧ ∃ n ss,
      (∀ z∈A₁,Holds M n ss (z.sentence p)) ∧
      (∀ z∈B₁,¬Holds M n ss (z.sentence p)) ∧
      (∀ z∈A₂,Holds M n ss (z.sentence q)) ∧
      (∀ z∈B₂,¬Holds M n ss (z.sentence q))) ↔
    AxisCutCompatible s A₁ B₁ ∧ AxisCutCompatible t A₂ B₂ := by
  constructor
  · rintro ⟨M,HM,n,ss,hA₁,hB₁,hA₂,hB₂⟩
    have HV:Satisfies M V0.Axiom := fun z hz=>HM z (Or.inl hz)
    have HC:Satisfies M (closedTwoPrime p q s t b) := (mixedCut_models_closed M p q s t b).mp HM
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro y hy
      apply le_of_not_gt
      intro hlt
      exact hB₁ y hy (HC _ ⟨_,Or.inr (Or.inl ⟨y.a,y.d,y.k,y.pos,y.den_pos,y.proper,hlt,rfl⟩),rfl⟩ n ss)
    · intro x hx y hy
      apply lt_of_not_ge
      intro hle
      exact hB₁ y hy (probe_holds_down M HV p (Fact.out : p.Prime).pos y x hle n ss (hA₁ x hx))
    · intro y hy
      apply le_of_not_gt
      intro hlt
      exact hB₂ y hy (HC _ ⟨_,Or.inr (Or.inr (Or.inl ⟨y.a,y.d,y.k,y.pos,y.den_pos,y.proper,hlt,rfl⟩)),rfl⟩ n ss)
    · intro x hx y hy
      apply lt_of_not_ge
      intro hle
      exact hB₂ y hy (probe_holds_down M HV q (Fact.out : q.Prime).pos y x hle n ss (hA₂ x hx))
  · rintro ⟨H₁,H₂⟩
    exact mixedCut_finite_pattern p q hpq hs ht hs1 ht1 hbs hbt A₁ B₁ A₂ B₂ H₁ H₂

end
end ATGPaperIIIActualMixedCut
#print axioms ATGPaperIIIActualMixedCut.close_from_all
#print axioms ATGPaperIIIActualMixedCut.probe_holds_down
#print axioms ATGPaperIIIActualMixedCut.mixedCut_finite_pattern_iff
