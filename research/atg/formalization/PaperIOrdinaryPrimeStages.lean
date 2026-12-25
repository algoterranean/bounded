import PaperIOrdinaryInterpreterModel
import PaperIIIInterpreterModularStages

namespace PaperI.OrdinaryInterpreterTransfer
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterModularStages
open ATGPaperIIIInterpreterSyntacticChain ATGPaperIIIModTheory ATGPaperIIINativeOnly
open PaperI.OrdinaryVerifier ATGPaperIIIInterpreterGrant

theorem modAnchor_in_union (p : Nat) : ProofIncl (modAnchor p) (anchoredProperUnion p) := by
  apply derives_mono
  intro z hz
  rcases hz with hv|rfl
  · exact Or.inl (Or.inl hv)
  · exact Or.inl (Or.inr (Or.inr ⟨0,by simp⟩))

theorem modUpper_in_union (p a d : Nat) (ha:0<a) (had:a<d) :
    ProofIncl (modUpper p a d) (anchoredProperUnion p) := by
  intro z hz
  apply derives_replace _ hz
  intro f hf
  rcases hf with hA|rfl
  · exact modAnchor_in_union p f (.axiomOf hA)
  · exact .axiomOf (Or.inr ⟨a,d,ha,had,rfl⟩)

theorem ordinary_UDec_modAnchor_independent (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) :
    ¬Provable (modAnchor p) OrdinaryUDecFormula ∧
    ¬Provable (modAnchor p) (.not OrdinaryUDecFormula) := by
  have h:=ordinary_UDec_anchored_union_independent p q hpq
  exact ⟨fun hd=>h.1 (modAnchor_in_union p _ hd),fun hd=>h.2 (modAnchor_in_union p _ hd)⟩

theorem ordinary_UDec_modLower_independent (p q a d : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) :
    ¬Provable (modLower p a d) OrdinaryUDecFormula ∧
    ¬Provable (modLower p a d) (.not OrdinaryUDecFormula) := by
  have h:=ordinary_UDec_modAnchor_independent p q hpq
  exact ⟨fun hd=>h.1 (anchor_contains_lower p a d _ hd),
    fun hd=>h.2 (anchor_contains_lower p a d _ hd)⟩

theorem ordinary_UDec_modUpper_independent (p q a d : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (ha:0<a) (had:a<d) :
    ¬Provable (modUpper p a d) OrdinaryUDecFormula ∧
    ¬Provable (modUpper p a d) (.not OrdinaryUDecFormula) := by
  have h:=ordinary_UDec_anchored_union_independent p q hpq
  exact ⟨fun hd=>h.1 (modUpper_in_union p a d ha had _ hd),
    fun hd=>h.2 (modUpper_in_union p a d ha had _ hd)⟩

theorem ordinary_UDec_V0mod_independent (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) :
    ¬Provable (fun z=>V0.Axiom z∨z=MOD p) OrdinaryUDecFormula ∧
    ¬Provable (fun z=>V0.Axiom z∨z=MOD p) (.not OrdinaryUDecFormula) := by
  have h:=ordinary_UDec_modAnchor_independent p q hpq
  have hi : ProofIncl (fun z=>V0.Axiom z∨z=MOD p) (modAnchor p) :=
    (proofIncl_iff_models _ _).mpr (fun M=>(anchor_mod_theory_equiv M p (Fact.out : p.Prime).pos).mp)
  exact ⟨fun hd=>h.1 (hi _ hd),fun hd=>h.2 (hi _ hd)⟩

end PaperI.OrdinaryInterpreterTransfer
#print axioms PaperI.OrdinaryInterpreterTransfer.modAnchor_in_union
#print axioms PaperI.OrdinaryInterpreterTransfer.modUpper_in_union
#print axioms PaperI.OrdinaryInterpreterTransfer.ordinary_UDec_modAnchor_independent
#print axioms PaperI.OrdinaryInterpreterTransfer.ordinary_UDec_modLower_independent
#print axioms PaperI.OrdinaryInterpreterTransfer.ordinary_UDec_modUpper_independent
#print axioms PaperI.OrdinaryInterpreterTransfer.ordinary_UDec_V0mod_independent
