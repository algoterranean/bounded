import PaperIIIActualKFullPatterns

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms
noncomputable section
set_option maxHeartbeats 3000000

abbrev KWideSide := Bool×WideProbe

def KWideSide.formula (p:Nat) (z:KWideSide) : FullFormula :=
  if z.1 then z.2.Bsentence else z.2.Hsentence p

theorem KWideSide.closed (p:Nat) (z:KWideSide) : fullScoped 0 0 (KWideSide.formula p z) := by
  rcases z with ⟨b,z⟩
  cases b <;> exact universalClose_closed _

/-- Finite propositional syntax over actual closed modular probes. -/
inductive KWideExpr where
  | atom : KWideSide → KWideExpr
  | truth : KWideExpr
  | falsum : KWideExpr
  | conj : KWideExpr → KWideExpr → KWideExpr
  | disj : KWideExpr → KWideExpr → KWideExpr
  | neg : KWideExpr → KWideExpr
  | imp : KWideExpr → KWideExpr → KWideExpr

def KWideExpr.formula (p:Nat) : KWideExpr → FullFormula
  | .atom z=>KWideSide.formula p z
  | .truth=>.truth
  | .falsum=>.falsum
  | .conj x y=>.and (x.formula p) (y.formula p)
  | .disj x y=>.or (x.formula p) (y.formula p)
  | .neg x=>.not (x.formula p)
  | .imp x y=>.implies (x.formula p) (y.formula p)

def KWideExpr.eval (v:KWideSide→Prop) : KWideExpr → Prop
  | .atom z=>v z
  | .truth=>True
  | .falsum=>False
  | .conj x y=>x.eval v ∧ y.eval v
  | .disj x y=>x.eval v ∨ y.eval v
  | .neg x=>¬x.eval v
  | .imp x y=>x.eval v → y.eval v

def KWideExpr.support : KWideExpr → List KWideSide
  | .atom z=>[z]
  | .truth=>[]
  | .falsum=>[]
  | .conj x y | .disj x y | .imp x y=>x.support++y.support
  | .neg x=>x.support

theorem KWideExpr.closed (p:Nat) (e:KWideExpr) :
    fullScoped 0 0 (e.formula p) := by
  induction e with
  | atom z=>exact KWideSide.closed p z
  | truth=>trivial
  | falsum=>trivial
  | conj x y hx hy | disj x y hx hy | imp x y hx hy=>exact ⟨hx,hy⟩
  | neg x hx=>exact hx

theorem KWideExpr.eval_holds (M:Model) (n:NEnv M) (ss:SEnv M) (p:Nat)
    (e:KWideExpr) (v:KWideSide→Prop)
    (h:∀ z∈e.support,Holds M n ss (KWideSide.formula p z) ↔ v z) :
    Holds M n ss (e.formula p) ↔ e.eval v := by
  induction e with
  | atom z=>exact h z (by simp [KWideExpr.support])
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

def KWideExpr.axisAtoms (e:KWideExpr) (b:Bool) : Finset WideProbe := by
  classical
  exact (e.support.filterMap (fun z=>if z.1=b then some z.2 else none)).toFinset

theorem KWideExpr.mem_axisAtoms (e:KWideExpr) (b:Bool) (z:WideProbe) :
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

def KWideExpr.pos (e:KWideExpr) (v:KWideSide→Prop) (b:Bool) : Finset WideProbe := by
  classical
  exact (e.axisAtoms b).filter (fun z=>v (b,z))
def KWideExpr.negSet (e:KWideExpr) (v:KWideSide→Prop) (b:Bool) : Finset WideProbe := by
  classical
  exact (e.axisAtoms b).filter (fun z=>¬v (b,z))

theorem KWideExpr.mem_pos (e:KWideExpr) (v:KWideSide→Prop) (b:Bool) (z:WideProbe) :
    z ∈ e.pos v b ↔ (b,z)∈e.support ∧ v (b,z) := by
  classical
  rw [pos,Finset.mem_filter,mem_axisAtoms]

theorem KWideExpr.mem_negSet (e:KWideExpr) (v:KWideSide→Prop) (b:Bool) (z:WideProbe) :
    z ∈ e.negSet v b ↔ (b,z)∈e.support ∧ ¬v (b,z) := by
  classical
  rw [negSet,Finset.mem_filter,mem_axisAtoms]

/-- Admissibility includes the genuine cross-axis B→H implication. -/
def KWideExpr.compatible (s t:ℝ) (e:KWideExpr) (v:KWideSide→Prop) : Prop :=
  KWideCompatible s t (e.pos v false) (e.negSet v false) (e.pos v true) (e.negSet v true)

theorem K_values_realized_iff (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t:ℝ} (ht:0<t) (hst:t≤s) (hs:s<1) (e:KWideExpr) (v:KWideSide→Prop) :
    (∃ M:Model.{0,0},Satisfies M (actualKCut p s t) ∧ ∃ n ss,
      ∀ z∈e.support,Holds M n ss (KWideSide.formula p z) ↔ v z) ↔ e.compatible s t v := by
  classical
  constructor
  · rintro ⟨M,HM,n,ss,H⟩
    apply (actualK_wide_finite_pattern_iff p q hpq ht hst hs
      (e.pos v false) (e.negSet v false) (e.pos v true) (e.negSet v true)).mp
    refine ⟨M,HM,n,ss,?_⟩
    apply (wideKContext_iff M p _ _ _ _ n ss).mpr
    refine ⟨?_,?_,?_,?_⟩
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
    obtain ⟨M,HM,n,ss,hΓ⟩:=(actualK_wide_finite_pattern_iff p q hpq ht hst hs
      (e.pos v false) (e.negSet v false) (e.pos v true) (e.negSet v true)).mpr H
    obtain ⟨hA₁,hB₁,hA₂,hB₂⟩:=(wideKContext_iff M p _ _ _ _ n ss).mp hΓ
    refine ⟨M,HM,n,ss,?_⟩
    rintro ⟨i,z⟩ hz
    cases i
    · change Holds M n ss (z.Hsentence p) ↔ v (false,z)
      by_cases hv:v (false,z)
      · exact iff_of_true (hA₁ z ((e.mem_pos v false z).mpr ⟨hz,hv⟩)) hv
      · exact iff_of_false (hB₁ z ((e.mem_negSet v false z).mpr ⟨hz,hv⟩)) hv
    · change Holds M n ss z.Bsentence ↔ v (true,z)
      by_cases hv:v (true,z)
      · exact iff_of_true (hA₂ z ((e.mem_pos v true z).mpr ⟨hz,hv⟩)) hv
      · exact iff_of_false (hB₂ z ((e.mem_negSet v true z).mpr ⟨hz,hv⟩)) hv

/-- Full finite Boolean fragment of the original K source, including both
    H and actual single B atoms at the full endpoint one. Not arbitrary
    first-order theoremhood. -/
theorem actualK_boolean_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t:ℝ} (ht:0<t) (hst:t≤s) (hs:s<1) (e:KWideExpr) :
    Provable (actualKCut p s t) (e.formula p) ↔
      ∀ v:KWideSide→Prop,e.compatible s t v → e.eval v := by
  constructor
  · intro h v hv
    obtain ⟨M,HM,n,ss,hV⟩:=(K_values_realized_iff p q hpq ht hst hs e v).mpr hv
    exact (e.eval_holds M n ss p v hV).mp (theorem_sound h M HM n ss)
  · intro H
    apply (literal_complete _ _).mpr
    intro M HM n ss
    let v:KWideSide→Prop:=fun z=>Holds M n ss (KWideSide.formula p z)
    have hV:∀ z∈e.support,Holds M n ss (KWideSide.formula p z) ↔ v z:=fun _ _=>Iff.rfl
    have hv:=(K_values_realized_iff p q hpq ht hst hs e v).mp ⟨M,HM,n,ss,hV⟩
    exact (e.eval_holds M n ss p v hV).mpr (H v hv)

end
end ATGPaperIIIActualMixedCut
#print axioms ATGPaperIIIActualMixedCut.KWideSide.closed
#print axioms ATGPaperIIIActualMixedCut.KWideExpr.closed
#print axioms ATGPaperIIIActualMixedCut.KWideExpr.eval_holds
#print axioms ATGPaperIIIActualMixedCut.KWideExpr.mem_axisAtoms
#print axioms ATGPaperIIIActualMixedCut.KWideExpr.mem_pos
#print axioms ATGPaperIIIActualMixedCut.KWideExpr.mem_negSet
#print axioms ATGPaperIIIActualMixedCut.K_values_realized_iff
#print axioms ATGPaperIIIActualMixedCut.actualK_boolean_exact
