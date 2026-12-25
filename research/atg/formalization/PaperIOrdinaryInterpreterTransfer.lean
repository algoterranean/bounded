import PaperIOrdinaryUDecSubtheory
import GuardedSubpowerRational
import PaperIIIInterpreterSyntacticEndpoint
import PaperIIIInterpreterAnchoredEndpoints

/-! Exact cross-manuscript transfer: the actual ordinary clock-free SAT
decision sentence remains independent over the whole proper rational
interpreter union, even allowing one characteristic's full prime-power
scan axioms and universal standard bounded facts. This is not a statement
about the conventional negative P≠NP assertion. -/
namespace PaperI.OrdinaryInterpreterTransfer
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardStrings ATG.StandardV0
open ATG.GuardedSubpowerDiagonal ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant
open ATGPaperIIIGenericScanGrant ATGPaperIIIModTheory ATGPaperIIINativeOnly
open PaperI.Native PaperI.NativeFormula PaperI.AdviceTheory
open PaperI.OrdinaryVerifier PaperI.OrdinaryUDecSubtheory

theorem fixedFamily_axiom_subpower (p a d : Nat) (had:a<d) (z : FullFormula)
    (hz : interpreterFixedFamily a d z) :
    theory p subpowerGuards z := by
  rcases hz with hv|⟨E,C,hE,rfl⟩
  · exact Or.inl hv
  · exact full_source_contains_rational_grant p a d had E C hE

theorem proper_B_provable_subpower (p a d : Nat) (ha:0<a) (had:a<d) :
    Provable (theory p subpowerGuards) (BGrant a d) := by
  have hB : Provable (interpreterStage a d) (BGrant a d) := .axiomOf (Or.inr rfl)
  have hF := (B_stage_syntactic_iff_fixed_family a d ha _).mp hB
  exact derives_mono (fixedFamily_axiom_subpower p a d had) hF

/-- One actual open theory, not a per-stage conditional argument. It
    includes the anchored base and every positive proper rational B
    interpreter grant; the full-scale B1 is deliberately absent. -/
def anchoredProperUnion (p : Nat) (z : FullFormula) : Prop :=
  anchoredBase p z ∨ ∃ a d,0<a ∧ a<d ∧ z=BGrant a d

theorem anchoredBase_axiom_subpower (p : Nat) (z : FullFormula)
    (hz : anchoredBase p z) : theory p subpowerGuards z := by
  rcases hz with hv|⟨φ,rfl,hφ⟩|⟨e,rfl⟩
  · exact Or.inl hv
  · refine Or.inr (Or.inl ⟨φ,rfl,?_⟩)
    intro n s
    exact (std_absoluteness φ n s).mpr (hφ _ _)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e,rfl⟩)))

theorem anchoredProperUnion_axiom_subpower (p : Nat) (z : FullFormula)
    (hz : anchoredProperUnion p z) : Provable (theory p subpowerGuards) z := by
  rcases hz with hbase|⟨a,d,ha,had,rfl⟩
  · exact .axiomOf (anchoredBase_axiom_subpower p z hbase)
  · exact proper_B_provable_subpower p a d ha had

theorem anchoredStage_in_union (p a d : Nat) (ha:0<a) (had:a<d) (z : FullFormula)
    (hz : anchoredStage p a d z) : anchoredProperUnion p z := by
  rcases hz with hV|hT|hM|rfl
  · exact Or.inl (Or.inl hV)
  · exact Or.inl (Or.inr (Or.inl hT))
  · exact Or.inl (Or.inr (Or.inr hM))
  · exact Or.inr ⟨a,d,ha,had,rfl⟩

theorem ordinary_UDec_anchored_union_independent (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) :
    ¬Provable (anchoredProperUnion p) OrdinaryUDecFormula ∧
    ¬Provable (anchoredProperUnion p) (.not OrdinaryUDecFormula) :=
  ordinary_UDec_independent_subtheory p q hpq _
    (anchoredProperUnion_axiom_subpower p)

theorem ordinary_TDec_anchored_union_nonproof (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) : ¬Provable (anchoredProperUnion p) OrdinaryTDecFormula := by
  intro h
  exact (ordinary_actual_full_subpower_nonproof p q hpq).2
    (derives_replace (anchoredProperUnion_axiom_subpower p) h)

theorem ordinary_UDec_anchored_stage_independent (p q a d : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (ha:0<a) (had:a<d) :
    ¬Provable (anchoredStage p a d) OrdinaryUDecFormula ∧
    ¬Provable (anchoredStage p a d) (.not OrdinaryUDecFormula) := by
  have h:=ordinary_UDec_anchored_union_independent p q hpq
  exact ⟨fun d'=>h.1 (derives_mono (anchoredStage_in_union p a d ha had) d'),
    fun d'=>h.2 (derives_mono (anchoredStage_in_union p a d ha had) d')⟩

theorem ordinary_UDec_bare_stage_independent (p q a d : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (ha:0<a) (had:a<d) :
    ¬Provable (interpreterStage a d) OrdinaryUDecFormula ∧
    ¬Provable (interpreterStage a d) (.not OrdinaryUDecFormula) := by
  have h:=ordinary_UDec_anchored_stage_independent p q a d hpq ha had
  have hm : ∀ z,interpreterStage a d z→anchoredStage p a d z := by
    intro z hz
    rcases hz with hv|rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inr (Or.inr rfl))
  exact ⟨fun d'=>h.1 (derives_mono hm d'),fun d'=>h.2 (derives_mono hm d')⟩

end PaperI.OrdinaryInterpreterTransfer
#print axioms PaperI.OrdinaryInterpreterTransfer.fixedFamily_axiom_subpower
#print axioms PaperI.OrdinaryInterpreterTransfer.proper_B_provable_subpower
#print axioms PaperI.OrdinaryInterpreterTransfer.anchoredProperUnion_axiom_subpower
#print axioms PaperI.OrdinaryInterpreterTransfer.ordinary_UDec_anchored_union_independent
#print axioms PaperI.OrdinaryInterpreterTransfer.ordinary_TDec_anchored_union_nonproof
#print axioms PaperI.OrdinaryInterpreterTransfer.ordinary_UDec_anchored_stage_independent
#print axioms PaperI.OrdinaryInterpreterTransfer.ordinary_UDec_bare_stage_independent
