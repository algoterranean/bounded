import TV0MixedSemanticOrder
import Mathlib.Computability.PartrecCode
import Mathlib.Tactic.DeriveEncodable

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open scoped Cardinal
noncomputable section

/- Effective finite syntax for the actual complete two-sorted formulas. -/
deriving instance Encodable for FullFormula

def axiomCode (c : Nat.Partrec.Code) : Theory :=
  fun z=>∃ n,Encodable.encode z∈c.eval n

def CEPresentation (T : Theory) : Prop :=
  ∃ f : ℕ→.ℕ,Nat.Partrec f ∧ ∀ z,T z ↔ ∃ n,Encodable.encode z∈f n

theorem cePresentation_iff_code (T : Theory) :
    CEPresentation T ↔ ∃ c : Nat.Partrec.Code,T=axiomCode c := by
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp hf
    refine ⟨c,?_⟩
    funext z
    apply propext
    rw [axiomCode,hc]
    exact h z
  · rintro ⟨c,rfl⟩
    exact ⟨c.eval,Nat.Partrec.Code.exists_code.mpr ⟨c,rfl⟩,fun _=>Iff.rfl⟩

def syntacticClosed (T : Theory) : Theory :=
  fun z=>fullScoped 0 0 z ∧ Provable T z

/-- A family may have any effective alternative presentation, not merely
    the particular resource-axiom presentation. -/
def effectiveSyntactic : Set Theory :=
  {S|∃ T : Theory,CEPresentation T ∧ S=syntacticClosed T}

def effectiveSemantic : Set Theory :=
  {S|∃ T : Theory,CEPresentation T ∧ S=semanticClosed T}

theorem effectiveSyntactic_range :
    effectiveSyntactic=Set.range (fun c : Nat.Partrec.Code=>syntacticClosed (axiomCode c)) := by
  ext S
  constructor
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨c,rfl⟩ := (cePresentation_iff_code T).mp hT
    exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨axiomCode c,(cePresentation_iff_code _).mpr ⟨c,rfl⟩,rfl⟩

theorem effectiveSemantic_range :
    effectiveSemantic=Set.range (fun c : Nat.Partrec.Code=>semanticClosed (axiomCode c)) := by
  ext S
  constructor
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨c,rfl⟩ := (cePresentation_iff_code T).mp hT
    exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨axiomCode c,(cePresentation_iff_code _).mpr ⟨c,rfl⟩,rfl⟩

theorem effectiveSyntactic_countable : effectiveSyntactic.Countable := by
  rw [effectiveSyntactic_range]
  exact Set.countable_range _

theorem effectiveSemantic_countable : effectiveSemantic.Countable := by
  rw [effectiveSemantic_range]
  exact Set.countable_range _

theorem continuum_minus_countable {α : Type} (S T : Set α)
    (hS : Cardinal.mk S=Cardinal.continuum) (hT : T.Countable) :
    Cardinal.mk (S\T : Set α)=Cardinal.continuum := by
  have hle : Cardinal.mk (S\T : Set α)≤Cardinal.continuum := (Cardinal.mk_le_mk_of_subset (show S\T ⊆ S from fun _ h=>h.1)).trans_eq hS
  apply le_antisymm hle
  by_contra! hbad
  have hcount : Cardinal.mk T≤ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hT
  have ht : Cardinal.mk T<Cardinal.continuum := hcount.trans_lt Cardinal.aleph0_lt_continuum
  have hsum := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hbad ht
  have hdiff := Cardinal.le_mk_diff_add_mk S T
  rw [hS] at hdiff
  exact (not_lt_of_ge hdiff) hsum

/-- Continuum many genuine closed mixed-prime intermediate systems have
    NO computably enumerable presentation in the same fixed language,
    even allowing arbitrary alternative c.e. axiom sets. -/
theorem mixedPareto_nonEffective_syntactic (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Cardinal.mk (Set.range (closedMixedPareto p q)\effectiveSyntactic : Set Theory)=Cardinal.continuum :=
  continuum_minus_countable _ _ (closedMixedPareto_continuum p q hpq) effectiveSyntactic_countable

theorem mixedPareto_nonEffective_semantic (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Cardinal.mk (Set.range (semanticMixedPareto p q)\effectiveSemantic : Set Theory)=Cardinal.continuum :=
  continuum_minus_countable _ _ (semanticMixedPareto_continuum p q hpq) effectiveSemantic_countable

#print axioms cePresentation_iff_code
#print axioms effectiveSyntactic_range
#print axioms effectiveSemantic_range
#print axioms effectiveSyntactic_countable
#print axioms effectiveSemantic_countable
#print axioms continuum_minus_countable
#print axioms mixedPareto_nonEffective_syntactic
#print axioms mixedPareto_nonEffective_semantic
end
end ATG.GuardedResourcePrograms
