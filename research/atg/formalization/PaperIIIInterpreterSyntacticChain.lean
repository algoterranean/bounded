import PaperIIIInterpreterStrictStage
import LiteralOpenCompleteness

namespace ATGPaperIIIInterpreterSyntacticChain
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterStageOrder ATGPaperIIIInterpreterStrictStage
open ATGPaperIIIInterpreterGrant ATG.GuardedResourcePrograms
noncomputable section

/-- Inclusion of actual theorem sets, using the repository's literal
    natural-deduction relation with universally interpreted open axioms. -/
def ProofIncl (S T : Theory) : Prop := ∀ z,Provable S z→Provable T z
def ProofStrict (S T : Theory) : Prop := ProofIncl S T ∧ ¬ProofIncl T S

/-- No external logical-completeness premise: use the actual Lean Henkin
    completeness for this literal calculus, including open axioms. -/
theorem proofIncl_iff_models (S T : Theory) : ProofIncl S T ↔
    ∀ M : Model.{0,0},Satisfies M T→Satisfies M S := by
  constructor
  · intro H M hM z hz n s
    exact theorem_sound (H z (.axiomOf hz)) M hM n s
  · intro H z hz
    exact (literal_complete T z).mpr (fun M hM n s=>theorem_sound hz M (H M hM) n s)

theorem models_separate_proofs (S T : Theory) (M : Model.{0,0})
    (HS : Satisfies M S) (HT : ¬Satisfies M T) : ¬ProofIncl T S :=
  fun h=>HT ((proofIncl_iff_models T S).mp h M HS)

theorem proofIncl_equiv_models (S T : Theory)
    (H : ∀ M : Model.{0,0},Satisfies M S↔Satisfies M T) :
    ∀ z,Provable S z↔Provable T z := by
  intro z
  constructor
  · exact (proofIncl_iff_models S T).mpr (fun M h=>(H M).mpr h) z
  · exact (proofIncl_iff_models T S).mpr (fun M h=>(H M).mp h) z

/-- Actual deductive equivalence at the full-scale manuscript endpoint. -/
theorem B1_provable_iff_TV0 (z : FullFormula) :
    Provable (interpreterStage 1 1) z ↔ Provable TV0Axiom z :=
  proofIncl_equiv_models _ _ B1_models_iff_TV0 z

/-- Actual deductive equivalence of the single fixed interpreter with the
    entire separately-fixed legal native code family, same positive scale. -/
theorem B_stage_provable_iff_fixed_family (p d : Nat) (hp : 0 < p) (z : FullFormula) :
    Provable (interpreterStage p d) z ↔ Provable (interpreterFixedFamily p d) z :=
  proofIncl_equiv_models _ _ (fun M=>B_stage_models_iff_fixed_family M p d hp) z

theorem B_stage_proof_mono (a d b e : Nat) (hd : 0 < d) (hab : a*e≤b*d) :
    ProofIncl (interpreterStage a d) (interpreterStage b e) :=
  (proofIncl_iff_models _ _).mpr (fun M=>B_stage_order M a d b e hd hab)

theorem B_stage_strict_syntax (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (hab : a*e<b*d) (hb : b<e) :
    ProofStrict (interpreterStage a d) (interpreterStage b e) := by
  obtain ⟨G,hG,hNot⟩:=B_stage_strict_proper p q hpq ha hd he hab hb
  exact ⟨B_stage_proof_mono a d b e hd hab.le,models_separate_proofs _ _ (hull G) hG hNot⟩

theorem B_stage_syntax_interval (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d : Nat} (ha : 0 < a) (had : a<d) :
    ProofStrict V0.Axiom (interpreterStage a d) ∧ ProofStrict (interpreterStage a d) TV0Axiom := by
  obtain ⟨hTop,hBase,⟨G,hG,hNot⟩,⟨K,hK,hNotK⟩⟩:=B_stage_proper_interval p q hpq ha had
  exact ⟨⟨(proofIncl_iff_models _ _).mpr hBase,models_separate_proofs _ _ (hull G) hG hNot⟩,
    ⟨(proofIncl_iff_models _ _).mpr hTop,models_separate_proofs _ _ (hull K) hK hNotK⟩⟩

/-- A proper rational mediant yields actual strict theorem-set inclusions. -/
theorem B_stage_syntax_dense (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (hab : a*e<b*d) (hb : b<e) :
    ProofStrict (interpreterStage a d) (interpreterStage (a+b) (d+e)) ∧
    ProofStrict (interpreterStage (a+b) (d+e)) (interpreterStage b e) := by
  obtain ⟨hTop,hBottom,⟨G,hG,hNot⟩,⟨K,hK,hNotK⟩⟩:=B_stage_dense p q hpq ha hd he hab hb
  exact ⟨⟨(proofIncl_iff_models _ _).mpr hBottom,models_separate_proofs _ _ (hull G) hG hNot⟩,
    ⟨(proofIncl_iff_models _ _).mpr hTop,models_separate_proofs _ _ (hull K) hK hNotK⟩⟩

/-- Exact rational order on all positive scales through the endpoint.
    No equality to a distinct rational parameter is hidden by syntax. -/
theorem B_stage_proof_iff_rate (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0 < a) (hd : 0 < d) (had : a≤d)
    (hb : 0 < b) (he : 0 < e) (hbe : b≤e) :
    ProofIncl (interpreterStage a d) (interpreterStage b e) ↔ a*e≤b*d := by
  constructor
  · intro H
    by_contra! hbad
    have hproper : b<e := by
      by_contra! h
      have hEq : b=e := by omega
      rw [hEq,Nat.mul_comm e d] at hbad
      exact (not_lt_of_ge (Nat.mul_le_mul_right e had)) hbad
    by_cases hEq:a=d
    · subst a
      have hT : ProofIncl TV0Axiom (interpreterStage d d) := by
        intro z hz
        exact B_stage_proof_mono 1 1 d d (by decide) (by simp) z ((B1_provable_iff_TV0 z).mpr hz)
      apply (B_stage_syntax_interval p q hpq hb hproper).2.2
      exact fun z hz=>H z (hT z hz)
    · have hA : a<d := by omega
      exact (B_stage_strict_syntax p q hpq hb he hd hbad hA).2 H
  · exact B_stage_proof_mono a d b e hd

/-- Exact theoremhood spectrum of the original B axiom itself, for
    positive rational scales through the full-scale endpoint. -/
theorem B_grant_provable_iff_rate (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0 < a) (hd : 0 < d) (had : a≤d)
    (hb : 0 < b) (he : 0 < e) (hbe : b≤e) :
    Provable (interpreterStage a d) (BGrant b e) ↔ b*d≤a*e := by
  constructor
  · intro H
    apply (B_stage_proof_iff_rate p q hpq hb he hbe ha hd had).mp
    intro z hz
    apply derives_replace _ hz
    rintro w (hv|rfl)
    · exact .axiomOf (Or.inl hv)
    · exact H
  · intro h
    exact B_stage_proof_mono b e a d he h _ (.axiomOf (Or.inr rfl))

end
end ATGPaperIIIInterpreterSyntacticChain
#print axioms ATGPaperIIIInterpreterSyntacticChain.proofIncl_iff_models
#print axioms ATGPaperIIIInterpreterSyntacticChain.models_separate_proofs
#print axioms ATGPaperIIIInterpreterSyntacticChain.proofIncl_equiv_models
#print axioms ATGPaperIIIInterpreterSyntacticChain.B1_provable_iff_TV0
#print axioms ATGPaperIIIInterpreterSyntacticChain.B_stage_provable_iff_fixed_family
#print axioms ATGPaperIIIInterpreterSyntacticChain.B_stage_proof_mono
#print axioms ATGPaperIIIInterpreterSyntacticChain.B_stage_strict_syntax
#print axioms ATGPaperIIIInterpreterSyntacticChain.B_stage_syntax_interval
#print axioms ATGPaperIIIInterpreterSyntacticChain.B_stage_syntax_dense
#print axioms ATGPaperIIIInterpreterSyntacticChain.B_stage_proof_iff_rate
#print axioms ATGPaperIIIInterpreterSyntacticChain.B_grant_provable_iff_rate
