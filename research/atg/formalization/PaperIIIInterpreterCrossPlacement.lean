import PaperIIIInterpreterModularOmission

namespace ATGPaperIIIInterpreterCrossPlacement
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIINativeOnly ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant
open ATGPaperIIIInterpreterSyntacticChain ATGPaperIIIInterpreterModularStages ATGPaperIIIInterpreterModularOmission
open ATG.GuardedResourcePrograms
noncomputable section
set_option linter.unusedVariables false

theorem anchor_omit_opposite_anchor (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    ¬Provable (modAnchor p) (nativeOnly q) := by
  intro H
  have HV : ProofIncl V0.Axiom (modAnchor p) := fun z hz=>derives_mono (fun _ h=>Or.inl h) hz
  have HI := (anchor_inclusion_iff _ q HV).mp H
  exact anchor_omit_opposite_guard p q hpq (a:=1) (d:=1) (by decide) (by decide) (by decide)
    (HI _ (anchor_contains_lower q 1 1 _ (lower_contains_guard q 1 1)))

/-- The different-prime lower stages (including their natural anchors)
    are genuinely incomparable, not just unequally parameterized. -/
theorem distinct_lower_incomparable (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d b e : Nat} (ha:0<a) (hd:0<d) (had:a≤d) (hb:0<b) (he:0<e) (hbe:b≤e) :
    ¬ProofIncl (modLower p a d) (modLower q b e) ∧
    ¬ProofIncl (modLower q b e) (modLower p a d) := by
  constructor
  · intro H
    exact anchor_omit_opposite_guard q p (Ne.symm hpq) ha hd had
      (anchor_contains_lower q b e _ (H _ (lower_contains_guard p a d)))
  · intro H
    exact anchor_omit_opposite_guard p q hpq hb he hbe
      (anchor_contains_lower p a d _ (H _ (lower_contains_guard q b e)))

/-- Distinct-prime proper upper stages are incomparable. -/
theorem distinct_upper_incomparable (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d b e : Nat} (ha:0<a) (hd:0<d) (had:a<d) (hb:0<b) (he:0<e) (hbe:b<e) :
    ¬ProofIncl (modUpper p a d) (modUpper q b e) ∧
    ¬ProofIncl (modUpper q b e) (modUpper p a d) := by
  constructor
  · intro H
    exact upper_omit_opposite_anchor q p (Ne.symm hpq) hb he hbe
      (H _ (.axiomOf (Or.inl (Or.inr rfl))))
  · intro H
    exact upper_omit_opposite_anchor p q hpq ha hd had
      (H _ (.axiomOf (Or.inl (Or.inr rfl))))

theorem lower_cross_upper_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d b e : Nat} (ha:0<a) (hd:0<d) (had:a≤d) (hb:0<b) (he:0<e) (hbe:b<e) :
    ProofIncl (modLower p a d) (modUpper q b e) ↔ a*e≤b*d := by
  constructor
  · intro H
    by_contra! h
    exact upper_omit_opposite_guard q p (Ne.symm hpq) hb he hd h had
      (H _ (lower_contains_guard p a d))
  · intro h z hz
    exact B_into_upper q b e _ (lower_contains_B_of_rate p a d b e (Fact.out : p.Prime).pos ha hb hd h _ hz)

theorem cross_upper_never_lower (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (a d b e : Nat) : ¬ProofIncl (modUpper q b e) (modLower p a d) := by
  intro H
  exact anchor_omit_opposite_anchor p q hpq
    (anchor_contains_lower p a d _ (H _ (.axiomOf (Or.inl (Or.inr rfl)))))

theorem lower_pure_B_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d b e : Nat} (ha:0<a) (hd:0<d) (had:a≤d) (hb:0<b) (he:0<e) (hbe:b<e) :
    ProofIncl (modLower p a d) (interpreterStage b e) ↔ a*e≤b*d := by
  constructor
  · intro H
    by_contra! h
    exact upper_omit_opposite_guard q p (Ne.symm hpq) hb he hd h had
      (B_into_upper q b e _ (H _ (lower_contains_guard p a d)))
  · exact lower_contains_B_of_rate p a d b e (Fact.out : p.Prime).pos ha hb hd

theorem pure_B_never_lower (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (a d : Nat) {b e : Nat} (hb:0<b) (he:0<e) (hbe:b≤e) :
    ¬ProofIncl (interpreterStage b e) (modLower p a d) := by
  intro H
  have hq := lower_contains_B_of_rate q b e b e (Fact.out : q.Prime).pos hb hb he (Nat.le_refl _)
  exact anchor_omit_opposite_guard p q hpq hb he hbe
    (anchor_contains_lower p a d _ (H _ (hq _ (lower_contains_guard q b e))))

theorem pure_B_upper_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d b e : Nat} (ha:0<a) (hd:0<d) (had:a≤d) (hb:0<b) (he:0<e) (hbe:b<e) :
    ProofIncl (interpreterStage a d) (modUpper p b e) ↔ a*e≤b*d := by
  constructor
  · intro H
    by_contra! h
    have hq:=lower_contains_B_of_rate q a d a d (Fact.out : q.Prime).pos ha ha hd (Nat.le_refl _)
    exact upper_omit_opposite_guard p q hpq hb he hd h had
      (H _ (hq _ (lower_contains_guard q a d)))
  · intro h z hz
    exact B_into_upper p b e _ (B_stage_proof_mono a d b e hd h _ hz)

theorem upper_never_pure_B (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (b e : Nat) {a d : Nat} (ha:0<a) (hd:0<d) (had:a<d) :
    ¬ProofIncl (modUpper p b e) (interpreterStage a d) := by
  intro H
  exact upper_omit_opposite_anchor q p (Ne.symm hpq) ha hd had
    (B_into_upper q a d _ (H _ (.axiomOf (Or.inl (Or.inr rfl)))))

/-- Same-prime upper-stage strict order through every proper interval. -/
theorem upper_strict_syntax (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d b e : Nat} (ha:0<a) (hd:0<d) (he:0<e) (hab:a*e<b*d) (hbe:b≤e) :
    ProofStrict (modUpper p a d) (modUpper p b e) := by
  refine ⟨upper_proof_mono p a d b e hd hab.le,?_⟩
  intro H
  have hb:0<b := by
    by_contra! h
    have h0:b=0:=by omega
    rw [h0,zero_mul] at hab;omega
  have hq:=lower_contains_B_of_rate q b e b e (Fact.out : q.Prime).pos hb hb he (Nat.le_refl _)
  exact upper_omit_opposite_guard p q hpq ha hd he hab hbe
    (H _ (B_into_upper p b e _ (hq _ (lower_contains_guard q b e))))

/-- Strict lower-chain separation for positive proper larger scale:
    enriched omission is used only as a countermodel source, not as
    an added axiom of the actual bare lower stages. -/
theorem lower_strict_syntax_proper (p : Nat) [Fact p.Prime]
    {a d b e : Nat} (ha:0<a) (hd:0<d) (he:0<e) (hab:a*e<b*d) (hbe:b<e) :
    ProofStrict (modLower p a d) (modLower p b e) := by
  refine ⟨lower_proof_mono p a d b e hd hab.le,?_⟩
  intro H
  have hf := H _ (lower_contains_guard p b e)
  have hf' : Provable (lowerTheory p a d) (guardedNativeGrant b e p) :=
    derives_mono (fun z hz=>hz.elim (fun hv=>Or.inl hv) (fun he=>Or.inr (Or.inr ⟨0,by simpa using he⟩))) hf
  exact (lower_strict_prime p ha hd he hab hbe).2.1 hf'

end
end ATGPaperIIIInterpreterCrossPlacement
#print axioms ATGPaperIIIInterpreterCrossPlacement.anchor_omit_opposite_anchor
#print axioms ATGPaperIIIInterpreterCrossPlacement.distinct_lower_incomparable
#print axioms ATGPaperIIIInterpreterCrossPlacement.distinct_upper_incomparable
#print axioms ATGPaperIIIInterpreterCrossPlacement.lower_cross_upper_iff
#print axioms ATGPaperIIIInterpreterCrossPlacement.cross_upper_never_lower
#print axioms ATGPaperIIIInterpreterCrossPlacement.lower_pure_B_iff
#print axioms ATGPaperIIIInterpreterCrossPlacement.pure_B_never_lower
#print axioms ATGPaperIIIInterpreterCrossPlacement.pure_B_upper_iff
#print axioms ATGPaperIIIInterpreterCrossPlacement.upper_never_pure_B
#print axioms ATGPaperIIIInterpreterCrossPlacement.upper_strict_syntax
#print axioms ATGPaperIIIInterpreterCrossPlacement.lower_strict_syntax_proper
