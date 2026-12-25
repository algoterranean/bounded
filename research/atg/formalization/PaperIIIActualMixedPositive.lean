import PaperIIIActualMixedPattern

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms
noncomputable section

/-- Positive propositional expressions over the actual closed modular probes. -/
inductive PositiveProbeExpr where
  | atom : SideProbe → PositiveProbeExpr
  | truth : PositiveProbeExpr
  | falsum : PositiveProbeExpr
  | conj : PositiveProbeExpr → PositiveProbeExpr → PositiveProbeExpr
  | disj : PositiveProbeExpr → PositiveProbeExpr → PositiveProbeExpr

def PositiveProbeExpr.formula (p q:Nat) : PositiveProbeExpr → FullFormula
  | .atom z=>sideGrant p q z
  | .truth=>.truth
  | .falsum=>.falsum
  | .conj x y=>.and (x.formula p q) (y.formula p q)
  | .disj x y=>.or (x.formula p q) (y.formula p q)

def PositiveProbeExpr.eval (v:SideProbe→Prop) : PositiveProbeExpr → Prop
  | .atom z=>v z
  | .truth=>True
  | .falsum=>False
  | .conj x y=>x.eval v ∧ y.eval v
  | .disj x y=>x.eval v ∨ y.eval v

def PositiveProbeExpr.support : PositiveProbeExpr → List SideProbe
  | .atom z=>[z]
  | .truth=>[]
  | .falsum=>[]
  | .conj x y=>x.support++y.support
  | .disj x y=>x.support++y.support

theorem positive_formula_closed (p q:Nat) (e:PositiveProbeExpr) :
    fullScoped 0 0 (e.formula p q) := by
  induction e with
  | atom z=>exact sideGrant_closed p q z
  | truth=>trivial
  | falsum=>trivial
  | conj x y hx hy=>exact ⟨hx,hy⟩
  | disj x y hx hy=>exact ⟨hx,hy⟩

theorem positive_eval_holds (M:Model) (n:NEnv M) (ss:SEnv M) (p q:Nat)
    (e:PositiveProbeExpr) (v:SideProbe→Prop)
    (h:∀ z∈e.support,Holds M n ss (sideGrant p q z) ↔ v z) :
    Holds M n ss (e.formula p q) ↔ e.eval v := by
  induction e with
  | atom z=>exact h z (by simp [PositiveProbeExpr.support])
  | truth=>rfl
  | falsum=>rfl
  | conj x y hx hy=>
    exact and_congr (hx (fun z hz=>h z (List.mem_append_left _ hz)))
      (hy (fun z hz=>h z (List.mem_append_right _ hz)))
  | disj x y hx hy=>
    exact or_congr (hx (fun z hz=>h z (List.mem_append_left _ hz)))
      (hy (fun z hz=>h z (List.mem_append_right _ hz)))

theorem positive_provable_of_admitted (p q:Nat) (s t b:ℝ) (e:PositiveProbeExpr)
    (h:e.eval (sideAdmitted s t)) : Provable (mixedCut p q s t b) (e.formula p q) := by
  apply (mixedCut_closed_provable p q s t b _).mpr
  induction e with
  | atom z=>exact .axiomOf (sideGrant_ax p q s t b z h)
  | truth=>exact .truthI
  | falsum=>exact False.elim h
  | conj x y hx hy=>exact .andI (hx h.1) (hy h.2)
  | disj x y hx hy=>rcases h with h|h; exact .orIL (hx h); exact .orIR (hy h)

/-- Actual original B-source positive propositional fragment: a positive expression
is provable iff its monotone evaluation at the strict admitted-atom vector is true.
One model simultaneously realizes that vector on the expression support, including
atoms at equality with a strict cut. No syntactic completeness assumption added. -/
theorem mixedCut_positive_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t b:ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1) (hbs:b≤s) (hbt:b≤t)
    (e:PositiveProbeExpr) :
    Provable (mixedCut p q s t b) (e.formula p q) ↔ e.eval (sideAdmitted s t) := by
  classical
  constructor
  · intro h
    let P:Finset Probe := (e.support.map Prod.snd).toFinset
    let A₁:=P.filter (fun z=>z.rate<s)
    let B₁:=P.filter (fun z=>s≤z.rate)
    let A₂:=P.filter (fun z=>z.rate<t)
    let B₂:=P.filter (fun z=>t≤z.rate)
    have H₁:AxisCutCompatible s A₁ B₁ := by
      constructor
      · intro y hy; exact (Finset.mem_filter.mp hy).2
      · intro x hx y hy
        exact (Finset.mem_filter.mp hx).2.trans_le (Finset.mem_filter.mp hy).2
    have H₂:AxisCutCompatible t A₂ B₂ := by
      constructor
      · intro y hy; exact (Finset.mem_filter.mp hy).2
      · intro x hx y hy
        exact (Finset.mem_filter.mp hx).2.trans_le (Finset.mem_filter.mp hy).2
    obtain ⟨M,HM,n,ss,hA₁,hB₁,hA₂,hB₂⟩:=mixedCut_finite_pattern p q hpq hs ht hs1 ht1 hbs hbt A₁ B₁ A₂ B₂ H₁ H₂
    apply (positive_eval_holds M n ss p q e _ ?_).mp (theorem_sound h M HM n ss)
    rintro ⟨i,z⟩ hz
    have hzP:z∈P:=List.mem_toFinset.mpr (List.mem_map_of_mem hz)
    cases i
    · change Holds M n ss (z.sentence p) ↔ z.rate<s
      by_cases hr:z.rate<s
      · exact iff_of_true (hA₁ z (Finset.mem_filter.mpr ⟨hzP,hr⟩)) hr
      · exact iff_of_false (hB₁ z (Finset.mem_filter.mpr ⟨hzP,le_of_not_gt hr⟩)) hr
    · change Holds M n ss (z.sentence q) ↔ z.rate<t
      by_cases hr:z.rate<t
      · exact iff_of_true (hA₂ z (Finset.mem_filter.mpr ⟨hzP,hr⟩)) hr
      · exact iff_of_false (hB₂ z (Finset.mem_filter.mpr ⟨hzP,le_of_not_gt hr⟩)) hr
  · exact positive_provable_of_admitted p q s t b e

end
end ATGPaperIIIActualMixedCut
#print axioms ATGPaperIIIActualMixedCut.positive_formula_closed
#print axioms ATGPaperIIIActualMixedCut.positive_eval_holds
#print axioms ATGPaperIIIActualMixedCut.positive_provable_of_admitted
#print axioms ATGPaperIIIActualMixedCut.mixedCut_positive_exact
