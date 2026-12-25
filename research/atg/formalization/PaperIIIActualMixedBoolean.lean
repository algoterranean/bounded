import PaperIIIActualMixedPatternExact

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms
noncomputable section

/-- Finite propositional syntax over actual closed modular probes. -/
inductive BooleanProbeExpr where
  | atom : SideProbe → BooleanProbeExpr
  | truth : BooleanProbeExpr
  | falsum : BooleanProbeExpr
  | conj : BooleanProbeExpr → BooleanProbeExpr → BooleanProbeExpr
  | disj : BooleanProbeExpr → BooleanProbeExpr → BooleanProbeExpr
  | neg : BooleanProbeExpr → BooleanProbeExpr
  | imp : BooleanProbeExpr → BooleanProbeExpr → BooleanProbeExpr

def BooleanProbeExpr.formula (p q:Nat) : BooleanProbeExpr → FullFormula
  | .atom z=>sideGrant p q z
  | .truth=>.truth
  | .falsum=>.falsum
  | .conj x y=>.and (x.formula p q) (y.formula p q)
  | .disj x y=>.or (x.formula p q) (y.formula p q)
  | .neg x=>.not (x.formula p q)
  | .imp x y=>.implies (x.formula p q) (y.formula p q)

def BooleanProbeExpr.eval (v:SideProbe→Prop) : BooleanProbeExpr → Prop
  | .atom z=>v z
  | .truth=>True
  | .falsum=>False
  | .conj x y=>x.eval v ∧ y.eval v
  | .disj x y=>x.eval v ∨ y.eval v
  | .neg x=>¬x.eval v
  | .imp x y=>x.eval v → y.eval v

def BooleanProbeExpr.support : BooleanProbeExpr → List SideProbe
  | .atom z=>[z]
  | .truth=>[]
  | .falsum=>[]
  | .conj x y | .disj x y | .imp x y=>x.support++y.support
  | .neg x=>x.support

theorem BooleanProbeExpr.closed (p q:Nat) (e:BooleanProbeExpr) :
    fullScoped 0 0 (e.formula p q) := by
  induction e with
  | atom z=>exact sideGrant_closed p q z
  | truth=>trivial
  | falsum=>trivial
  | conj x y hx hy | disj x y hx hy | imp x y hx hy=>exact ⟨hx,hy⟩
  | neg x hx=>exact hx

theorem BooleanProbeExpr.eval_holds (M:Model) (n:NEnv M) (ss:SEnv M) (p q:Nat)
    (e:BooleanProbeExpr) (v:SideProbe→Prop)
    (h:∀ z∈e.support,Holds M n ss (sideGrant p q z) ↔ v z) :
    Holds M n ss (e.formula p q) ↔ e.eval v := by
  induction e with
  | atom z=>exact h z (by simp [BooleanProbeExpr.support])
  | truth=>rfl
  | falsum=>rfl
  | conj x y hx hy=>
    exact and_congr (hx (fun z hz=>h z (List.mem_append_left _ hz)))
      (hy (fun z hz=>h z (List.mem_append_right _ hz)))
  | disj x y hx hy=>
    exact or_congr (hx (fun z hz=>h z (List.mem_append_left _ hz)))
      (hy (fun z hz=>h z (List.mem_append_right _ hz)))
  | neg x hx=>exact not_congr (hx h)
  | imp x y hx hy=>
    exact imp_congr (hx (fun z hz=>h z (List.mem_append_left _ hz)))
      (hy (fun z hz=>h z (List.mem_append_right _ hz)))

def BooleanProbeExpr.axisAtoms (e:BooleanProbeExpr) (b:Bool) : Finset Probe := by
  classical
  exact (e.support.filterMap (fun z=>if z.1=b then some z.2 else none)).toFinset

theorem BooleanProbeExpr.mem_axisAtoms (e:BooleanProbeExpr) (b:Bool) (z:Probe) :
    z ∈ e.axisAtoms b ↔ (b,z)∈e.support := by
  classical
  unfold axisAtoms
  rw [List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨⟨c,x⟩,hx,he⟩
    by_cases hc:c=b
    · subst c
      simp at he
      subst x
      exact hx
    · simp [hc] at he
  · intro h
    exact ⟨(b,z),h,by simp⟩

def BooleanProbeExpr.pos (e:BooleanProbeExpr) (v:SideProbe→Prop) (b:Bool) : Finset Probe := by
  classical
  exact (e.axisAtoms b).filter (fun z=>v (b,z))
def BooleanProbeExpr.negSet (e:BooleanProbeExpr) (v:SideProbe→Prop) (b:Bool) : Finset Probe := by
  classical
  exact (e.axisAtoms b).filter (fun z=>¬v (b,z))

theorem BooleanProbeExpr.mem_pos (e:BooleanProbeExpr) (v:SideProbe→Prop) (b:Bool) (z:Probe) :
    z ∈ e.pos v b ↔ (b,z)∈e.support ∧ v (b,z) := by
  classical
  rw [pos,Finset.mem_filter,mem_axisAtoms]

theorem BooleanProbeExpr.mem_negSet (e:BooleanProbeExpr) (v:SideProbe→Prop) (b:Bool) (z:Probe) :
    z ∈ e.negSet v b ↔ (b,z)∈e.support ∧ ¬v (b,z) := by
  classical
  rw [negSet,Finset.mem_filter,mem_axisAtoms]

/-- A valuation is admissible exactly when each false probe is at or above the
corresponding open source cutoff and every true probe on the same axis has
strictly smaller rate than every false probe. Only used atoms are constrained. -/
def BooleanProbeExpr.compatible (s t:ℝ) (e:BooleanProbeExpr) (v:SideProbe→Prop) : Prop :=
  AxisCutCompatible s (e.pos v false) (e.negSet v false) ∧
  AxisCutCompatible t (e.pos v true) (e.negSet v true)

theorem mixedCut_values_realized_iff (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t b:ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1) (hbs:b≤s) (hbt:b≤t)
    (e:BooleanProbeExpr) (v:SideProbe→Prop) :
    (∃ M:Model.{0,0},Satisfies M (mixedCut p q s t b) ∧ ∃ n ss,
      ∀ z∈e.support,Holds M n ss (sideGrant p q z) ↔ v z) ↔ e.compatible s t v := by
  classical
  constructor
  · rintro ⟨M,HM,n,ss,H⟩
    apply (mixedCut_finite_pattern_iff p q hpq hs ht hs1 ht1 hbs hbt
      (e.pos v false) (e.negSet v false) (e.pos v true) (e.negSet v true)).mp
    refine ⟨M,HM,n,ss,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨hm,hv⟩:=(e.mem_pos v false z).mp hz
      exact (H (false,z) hm).mpr hv
    · intro z hz
      obtain ⟨hm,hv⟩:=(e.mem_negSet v false z).mp hz
      exact fun h=>hv ((H (false,z) hm).mp h)
    · intro z hz
      obtain ⟨hm,hv⟩:=(e.mem_pos v true z).mp hz
      exact (H (true,z) hm).mpr hv
    · intro z hz
      obtain ⟨hm,hv⟩:=(e.mem_negSet v true z).mp hz
      exact fun h=>hv ((H (true,z) hm).mp h)
  · intro H
    obtain ⟨M,HM,n,ss,hA₁,hB₁,hA₂,hB₂⟩:= (mixedCut_finite_pattern_iff p q hpq hs ht hs1 ht1 hbs hbt
      (e.pos v false) (e.negSet v false) (e.pos v true) (e.negSet v true)).mpr H
    refine ⟨M,HM,n,ss,?_⟩
    rintro ⟨i,z⟩ hz
    cases i
    · by_cases hv:v (false,z)
      · exact iff_of_true (hA₁ z ((e.mem_pos v false z).mpr ⟨hz,hv⟩)) hv
      · exact iff_of_false (hB₁ z ((e.mem_negSet v false z).mpr ⟨hz,hv⟩)) hv
    · by_cases hv:v (true,z)
      · exact iff_of_true (hA₂ z ((e.mem_pos v true z).mpr ⟨hz,hv⟩)) hv
      · exact iff_of_false (hB₂ z ((e.mem_negSet v true z).mpr ⟨hz,hv⟩)) hv

/-- Full finite Boolean fragment, including negation and implication. An
actual closed finite propositional combination of proper prime-power probes
is derivable exactly when every admissible valuation of its used atoms makes
it true. Both sides are exact, with no extra model/logic hypothesis. -/
theorem mixedCut_boolean_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t b:ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1) (hbs:b≤s) (hbt:b≤t)
    (e:BooleanProbeExpr) :
    Provable (mixedCut p q s t b) (e.formula p q) ↔
      ∀ v:SideProbe→Prop,e.compatible s t v → e.eval v := by
  constructor
  · intro h v hv
    obtain ⟨M,HM,n,ss,hV⟩:= (mixedCut_values_realized_iff p q hpq hs ht hs1 ht1 hbs hbt e v).mpr hv
    exact (e.eval_holds M n ss p q v hV).mp (theorem_sound h M HM n ss)
  · intro H
    apply (literal_complete _ _).mpr
    intro M HM n ss
    let v:SideProbe→Prop:=fun z=>Holds M n ss (sideGrant p q z)
    have hV:∀ z∈e.support,Holds M n ss (sideGrant p q z) ↔ v z:=fun _ _=>Iff.rfl
    have hv := (mixedCut_values_realized_iff p q hpq hs ht hs1 ht1 hbs hbt e v).mp ⟨M,HM,n,ss,hV⟩
    exact (e.eval_holds M n ss p q v hV).mpr (H v hv)

end
end ATGPaperIIIActualMixedCut
#print axioms ATGPaperIIIActualMixedCut.BooleanProbeExpr.closed
#print axioms ATGPaperIIIActualMixedCut.BooleanProbeExpr.eval_holds
#print axioms ATGPaperIIIActualMixedCut.BooleanProbeExpr.mem_axisAtoms
#print axioms ATGPaperIIIActualMixedCut.BooleanProbeExpr.mem_pos
#print axioms ATGPaperIIIActualMixedCut.BooleanProbeExpr.mem_negSet
#print axioms ATGPaperIIIActualMixedCut.mixedCut_values_realized_iff
#print axioms ATGPaperIIIActualMixedCut.mixedCut_boolean_exact
