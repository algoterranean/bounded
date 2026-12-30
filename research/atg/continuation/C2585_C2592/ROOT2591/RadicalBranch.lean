import Std
namespace RadicalBranch2591

/-- On an affine coset whose difference-space lies in the radical,
the quadratic second difference vanishes. This is the exact Boolean
algebra step; construction of the radical basis is external. -/
theorem affine_coset_difference (q0 qv qw qvw : Bool)
    (h : qvw ^^ qv ^^ qw ^^ q0 = false) :
    (qvw ^^ q0) = ((qv ^^ q0) ^^ (qw ^^ q0)) := by
  cases q0 <;> cases qv <;> cases qw <;> cases qvw <;> simp_all

/-- Enumeration of actual active-form assignments is complete once
a candidate's form values are read; each rejected branch is sound. -/
theorem branch_cover_negative {W B : Type}
    (valid : W → Prop) (active : W → B) (branch : B → W → Prop)
    (cover : ∀ w, valid w → branch (active w) w)
    (rejected : ∀ b w, branch b w → ¬valid w) :
    ∀ w, ¬valid w := by
  intro w hw
  exact rejected (active w) w (cover w hw) hw

/-- Picking a true literal in every clause yields a genuine
sufficient subcondition, not merely approximate clause acceptance. -/
theorem selected_clause_cover {Clause Lit W : Type}
    (clauses : List Clause) (member : Clause→Lit→Prop)
    (holds : W→Lit→Prop) (chosen : Clause→Lit) (w : W)
    (good : ∀ c∈clauses, member c (chosen c) ∧ holds w (chosen c)) :
    ∀ c∈clauses, ∃ l, member c l ∧ holds w l := by
  intro c hc
  exact ⟨chosen c,good c hc⟩

#print axioms affine_coset_difference
#print axioms branch_cover_negative
#print axioms selected_clause_cover
end RadicalBranch2591
