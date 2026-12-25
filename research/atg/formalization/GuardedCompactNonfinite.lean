import GuardedCompactFiber
import GuardedNonfinite
import Mathlib.Topology.Order.Compact

/-! Actual finite-basis obstruction for compact families of native
mixed-prime theories. No finite resource assumption on the candidate
axioms: arbitrary closed literal sentences may be added to closed V0.
The proof uses actual finite derivation support and a genuine common
dual-hull countermodel, not cardinality of possible presentations. -/
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms ATG.PaperIIICatalan
noncomputable section

theorem point_finite_shrink (p q : Nat) (u : ResourcePoint) (hu : properPoint u)
    (L : List FullFormula) (hL : ∀ z∈L,mixedPointTheory p q u z) :
    ∃ S T : ℝ,0<S ∧ 0<T ∧ S<u.1 ∧ T<u.2 ∧
      ∀ z∈L,Provable (closedTwoPrime p q S T 0) z := by
  have hconj : Provable (closedTwoPrime p q u.1 u.2 0) (conjunction L) :=
    conjunction_intro L (fun z hz=>(hL z hz).2)
  obtain ⟨S,T,hS,hT,hSu,hTu,hc⟩:=closed_proof_shrink p q hu.1 hu.2.1 _ hconj
  exact ⟨S,T,hS,hT,hSu,hTu,fun z hz=>conjunction_elim L hz hc⟩

/-- Construct a genuinely new common consequence and an ACTUAL
countermodel of any finite subset of the common theory. Only attainment
of a proper first-coordinate minimum is needed. -/
theorem finite_common_countermodel_min (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A : Set ResourcePoint) (hproper : ∀ u∈A,properPoint u)
    (u : ResourcePoint) (hu : u∈A) (hmin : ∀ v∈A,u.1≤v.1)
    (L : List FullFormula) (hL : ∀ z∈L,compactCommon p q A z) :
    ∃ z : FullFormula,compactCommon p q A z ∧
      ∃ M : Model.{0,0}, Satisfies M (finiteExtension L) ∧ Nonempty M.Str ∧
        ∀ n ss,¬Holds M n ss z := by
  have hUp := hproper u hu
  obtain ⟨S,T,hS,hT,hSu,hTu,hproof⟩:=point_finite_shrink p q u hUp L (fun z hz=>hL z hz u hu)
  obtain ⟨a,d,ha,hd,had,hSa,haU⟩:=exists_rate_between hS.le hSu hUp.2.2.1
  let z:=universalClose (guardedNativeGrant a d p)
  have hz : compactCommon p q A z := by
    intro v hv
    refine ⟨universalClose_closed _,?_⟩
    have hr := haU.trans_le (hmin v hv)
    exact .axiomOf ⟨_,Or.inr (Or.inl ⟨a,d,0,ha,hd,had,hr,by simp [z]⟩),rfl⟩
  obtain ⟨M,hM,hStr,hP,hQ⟩:=twoPrime_joint_upper_band p q hpq hS.le hT.le hS.le hT.le
      hSa hTu (rate_proper hd had).le hUp.2.2.2
  refine ⟨z,hz,M,?_,hStr,?_⟩
  · intro w hw n ss
    rcases hw with ⟨v,hv,rfl⟩|hw
    · exact hM _ ⟨v,Or.inl hv,rfl⟩ n ss
    · exact sound (hproof w hw) M hM n ss (by simp [ContextHolds])
  · intro n ss
    simpa [z] using hP 0 a d ha hd had le_rfl n ss

/-- Every nonempty compact proper family has a positive attained
minimum; the preceding concrete countermodel theorem applies. -/
theorem finite_common_countermodel (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A : Set ResourcePoint) (hA : IsCompact A) (hne : A.Nonempty)
    (hproper : ∀ u∈A,properPoint u)
    (L : List FullFormula) (hL : ∀ z∈L,compactCommon p q A z) :
    ∃ z : FullFormula,compactCommon p q A z ∧
      ∃ M : Model.{0,0}, Satisfies M (finiteExtension L) ∧ Nonempty M.Str ∧
        ∀ n ss,¬Holds M n ss z := by
  obtain ⟨u,hu,hmin⟩:=hA.exists_isMinOn hne continuous_fst.continuousOn
  exact finite_common_countermodel_min p q hpq A hproper u hu (fun v hv=>hmin hv) L hL

/-- No finite collection of arbitrary closed axioms over the literal
closed V0 base presents the actual common consequence theory of ANY
nonempty compact proper two-prime family. -/
theorem compact_common_not_finite_extension (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A : Set ResourcePoint) (hA : IsCompact A) (hne : A.Nonempty)
    (hproper : ∀ u∈A,properPoint u)
    (L : List FullFormula) (hclosed : ∀ z∈L,fullScoped 0 0 z) :
    ¬(compactCommon p q A=syntacticClosed (finiteExtension L)) := by
  intro he
  have hL : ∀ z∈L,compactCommon p q A z := by
    intro z hz
    rw [he]
    exact ⟨hclosed z hz,.axiomOf (Or.inr hz)⟩
  obtain ⟨z,hz,M,hM,⟨w⟩,hnot⟩:=finite_common_countermodel p q hpq A hA hne hproper L hL
  rw [he] at hz
  exact (countermodel_nonproof M hM (fun _=>M.zero) (fun _=>w) (hnot _ _)) hz.2

/-- Even the semantic closure of a finite extension cannot present
this syntactically defined common theory. This does not identify
semantic and syntactic common consequences or assume completeness. -/
theorem compact_common_not_finite_semantic_extension (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A : Set ResourcePoint) (hA : IsCompact A) (hne : A.Nonempty)
    (hproper : ∀ u∈A,properPoint u)
    (L : List FullFormula) (hclosed : ∀ z∈L,fullScoped 0 0 z) :
    ¬(compactCommon p q A=semanticClosed (finiteExtension L)) := by
  intro he
  have hL : ∀ z∈L,compactCommon p q A z := by
    intro z hz
    rw [he]
    exact ⟨hclosed z hz,fun M hM n ss=>hM _ (Or.inr hz) n ss⟩
  obtain ⟨z,hz,M,hM,⟨w⟩,hnot⟩:=finite_common_countermodel p q hpq A hA hne hproper L hL
  rw [he] at hz
  exact hnot _ _ (hz.2 M hM (fun _=>M.zero) (fun _=>w))

#print axioms point_finite_shrink
#print axioms finite_common_countermodel_min
#print axioms finite_common_countermodel
#print axioms compact_common_not_finite_extension
#print axioms compact_common_not_finite_semantic_extension
end
end ATG.GuardedResourcePrograms
