import PaperIIIInterpreterFullPrimeChain

namespace ATGPaperIIIInterpreterProperUnions
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIINativeOnly ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant
open ATGPaperIIIInterpreterSyntacticChain ATGPaperIIIInterpreterModularStages
open ATGPaperIIIInterpreterFullPrimeChain ATGPaperIIIInterpreterModularOmission ATGPaperIIIInterpreterCrossPlacement
open ATG.GuardedResourcePrograms
set_option linter.unusedSimpArgs false
noncomputable section

theorem anchor_incomparable (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    ¬ProofIncl (modAnchor p) (modAnchor q) ∧ ¬ProofIncl (modAnchor q) (modAnchor p) := by
  exact ⟨fun H=>anchor_omit_opposite_anchor q p (Ne.symm hpq) (H _ (.axiomOf (Or.inr rfl))),
    fun H=>anchor_omit_opposite_anchor p q hpq (H _ (.axiomOf (Or.inr rfl)))⟩

theorem B_anchor_incomparable (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d : Nat} (ha:0<a) (hd:0<d) (had:a<d) :
    ¬ProofIncl (interpreterStage a d) (modAnchor p) ∧ ¬ProofIncl (modAnchor p) (interpreterStage a d) := by
  constructor
  · intro H
    have hq:=lower_contains_B_of_rate q a d a d (Fact.out : q.Prime).pos ha ha hd (Nat.le_refl _)
    exact anchor_omit_opposite_guard p q hpq ha hd had.le (H _ (hq _ (lower_contains_guard q a d)))
  · intro H
    exact upper_omit_opposite_anchor q p (Ne.symm hpq) ha hd had
      (B_into_upper q a d _ (H _ (.axiomOf (Or.inr rfl))))

theorem lower_other_anchor_incomparable (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d : Nat} (ha:0<a) (hd:0<d) (had:a≤d) :
    ¬ProofIncl (modLower p a d) (modAnchor q) ∧ ¬ProofIncl (modAnchor q) (modLower p a d) := by
  constructor
  · intro H
    exact anchor_omit_opposite_guard q p (Ne.symm hpq) ha hd had (H _ (lower_contains_guard p a d))
  · intro H
    exact anchor_omit_opposite_anchor p q hpq (anchor_contains_lower p a d _ (H _ (.axiomOf (Or.inr rfl))))

/-- Every finite support from a sequence's union of axioms can be
    collected as actual derivable premises in a single later stage. The
    sequence need only be monotone in proof sets, not literal axiom sets. -/
theorem directed_proof_union (T : Nat→Theory)
    (hm : ∀ i j,i≤j→ProofIncl (T i) (T j)) (z : FullFormula) :
    Provable (fun w=>∃ i,T i w) z ↔ ∃ i,Provable (T i) z := by
  constructor
  · intro hd
    obtain ⟨L,hL,hproof⟩:=derives_finite_support hd
    have helper (K : List FullFormula) (hK : ∀ w∈K,∃ i,T i w) :
        ∃ i,∀ w∈K,Provable (T i) w := by
      induction K with
      | nil=>exact ⟨0,by simp⟩
      | cons w ws ih=>
        obtain ⟨i,hi⟩:=hK w (by simp)
        obtain ⟨j,hj⟩:=ih (fun x hx=>hK x (by simp [hx]))
        refine ⟨max i j,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hm i _ (Nat.le_max_left ..) _ (.axiomOf hi)
        · exact hm j _ (Nat.le_max_right ..) _ (hj x hx)
    obtain ⟨i,hi⟩:=helper L hL
    exact ⟨i,derives_replace hi hproof⟩
  · rintro ⟨i,hi⟩
    exact derives_mono (fun _ hz=>⟨i,hz⟩) hi

def properUnion (T : Nat→Nat→Theory) : Theory :=
  fun z=>∃ a d,0<a ∧ a<d ∧ T a d z

theorem cofinal_cross (a d : Nat) (h : a<d) : a*(d+2)≤(d+1)*d := by
  have H := Nat.mul_le_mul_right (d+2) (Nat.succ_le_iff.mpr h)
  simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul,Nat.mul_add] at H
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

theorem cofinal_mono (i j : Nat) (h : i≤j) : (i+1)*(j+2)≤(j+1)*(i+2) := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  rw [Nat.mul_comm j i]
  omega

/-- Actual proper rational half-union provability is finite-stage
    provability, witnessed by the explicit cofinal ratios (i+1)/(i+2). -/
theorem proper_union_finite (T : Nat→Nat→Theory)
    (hm : ∀ a d b e,0<d→a*e≤b*d→ProofIncl (T a d) (T b e)) (z : FullFormula) :
    Provable (properUnion T) z ↔ ∃ i,Provable (T (i+1) (i+2)) z := by
  constructor
  · intro H
    have h : Provable (fun w=>∃ i,T (i+1) (i+2) w) z := by
      apply derives_replace _ H
      rintro w ⟨a,d,ha,had,hw⟩
      exact derives_mono (fun w hz=>⟨d,hz⟩)
        (hm a d (d+1) (d+2) (by omega) (cofinal_cross a d had) _ (.axiomOf hw))
    exact (directed_proof_union (fun i=>T (i+1) (i+2))
      (fun i j hij=>hm _ _ _ _ (by omega) (cofinal_mono i j hij)) z).mp h
  · rintro ⟨i,hi⟩
    exact derives_mono (fun _ h=>⟨i+1,i+2,by omega,by omega,h⟩) hi

theorem pure_proper_union_omit_TV0 (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    ¬Provable (properUnion interpreterStage) MCVP := by
  intro H
  obtain ⟨i,h⟩ := (proper_union_finite interpreterStage B_stage_proof_mono MCVP).mp H
  have hIncl : ProofIncl TV0Axiom (interpreterStage (i+1) (i+2)) := by
    intro z hz
    apply derives_replace _ hz
    rintro w (hv|rfl)
    · exact .axiomOf (Or.inl hv)
    · exact h
  exact (B_stage_syntax_interval p q hpq (a:=i+1) (d:=i+2) (by omega) (by omega)).2.2 hIncl

theorem lower_proper_union_omit_anchor (p : Nat) [Fact p.Prime] :
    ¬Provable (properUnion (modLower p)) (nativeOnly p) := by
  intro H
  obtain ⟨i,h⟩ := (proper_union_finite (modLower p) (lower_proof_mono p) (nativeOnly p)).mp H
  exact (lower_strict_anchor p (a:=i+1) (d:=i+2) (by omega) (by omega) (by omega)).2
    ((anchor_inclusion_iff _ p (base_into_lower p (i+1) (i+2))).mp h)

theorem upper_proper_union_omit_TV0 (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    ¬Provable (properUnion (modUpper p)) MCVP := by
  intro H
  obtain ⟨i,h⟩ := (proper_union_finite (modUpper p) (upper_proof_mono p) MCVP).mp H
  have hIncl : ProofIncl TV0Axiom (modUpper p (i+1) (i+2)) := by
    intro z hz
    apply derives_replace _ hz
    rintro w (hv|rfl)
    · exact .axiomOf (Or.inl (Or.inl hv))
    · exact h
  exact (upper_strict_top p q hpq (a:=i+1) (d:=i+2) (by omega) (by omega) (by omega)).2 hIncl

end
end ATGPaperIIIInterpreterProperUnions
#print axioms ATGPaperIIIInterpreterProperUnions.anchor_incomparable
#print axioms ATGPaperIIIInterpreterProperUnions.B_anchor_incomparable
#print axioms ATGPaperIIIInterpreterProperUnions.lower_other_anchor_incomparable
#print axioms ATGPaperIIIInterpreterProperUnions.directed_proof_union
#print axioms ATGPaperIIIInterpreterProperUnions.cofinal_cross
#print axioms ATGPaperIIIInterpreterProperUnions.cofinal_mono
#print axioms ATGPaperIIIInterpreterProperUnions.proper_union_finite
#print axioms ATGPaperIIIInterpreterProperUnions.pure_proper_union_omit_TV0
#print axioms ATGPaperIIIInterpreterProperUnions.lower_proper_union_omit_anchor
#print axioms ATGPaperIIIInterpreterProperUnions.upper_proper_union_omit_TV0
