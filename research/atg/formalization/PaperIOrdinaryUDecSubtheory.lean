import PaperIOrdinaryUDecStandard
import PaperIIIDeductiveLattice

/-! The actual ordinary clock-free independence theorem descends to
any literal theory whose axioms are derivable in the full subpower
theory, including actual separately fixed smaller grant axioms. -/
namespace PaperI.OrdinaryUDecSubtheory
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.OrdinaryUDecStandard PaperI.AdviceTheory
open ATG.GuardedSubpowerDiagonal

theorem ordinary_UDec_independent_subtheory (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (T : Theory)
    (hT:∀ φ,T φ→Provable (theory p subpowerGuards) φ) :
    ¬Provable T OrdinaryUDecFormula ∧ ¬Provable T (.not OrdinaryUDecFormula) := by
  have h:=ordinary_UDec_independent_full_subpower p q hpq
  exact ⟨fun d=>h.1 (derives_replace hT d),fun d=>h.2 (derives_replace hT d)⟩

theorem ordinary_UDec_independent_axiom_subset (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (T : Theory) (hT:∀ φ,T φ→theory p subpowerGuards φ) :
    ¬Provable T OrdinaryUDecFormula ∧ ¬Provable T (.not OrdinaryUDecFormula) :=
  ordinary_UDec_independent_subtheory p q hpq T (fun φ h=>.axiomOf (hT φ h))

#print axioms ordinary_UDec_independent_subtheory
#print axioms ordinary_UDec_independent_axiom_subset
end PaperI.OrdinaryUDecSubtheory
