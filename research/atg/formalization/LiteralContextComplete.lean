import LiteralOpenCompleteness

namespace ATG.TwoSorted
open FullFormula
open ATG.GuardedResourcePrograms

/-- Deduction over a list of local assumptions, without treating any of
    the open assumptions as universally closed theory axioms. -/
theorem context_deduction {T : Theory} (Γ : List FullFormula) (p : FullFormula) :
    Derives T Γ p↔Provable T (.implies (conjunction Γ) p) := by
  constructor
  · intro h
    apply Derives.impI
    -- Local assumptions can be recovered from their one conjunction.
    suffices d : Derives T [conjunction Γ] (conjunction Γ) by
      induction Γ generalizing p with
      | nil=>
        exact .weakening (by simp) h
      | cons q Γ ih=>
        have hq : Derives T Γ (.implies q p) := .impI h
        have hh := ih (.implies q p) hq (.hyp (by simp))
        -- Derive the implication in the empty context, then apply to the
        -- two actual projections from the new local conjunction.
        have hh' : Derives T [] (.implies (conjunction Γ) (.implies q p)) := .impI hh
        have hd : Derives T [conjunction (q::Γ)] (.implies (conjunction Γ) (.implies q p)) :=
          .weakening (by simp) hh'
        have hc : Derives T [conjunction (q::Γ)] (conjunction Γ) := .andER d
        have hq' : Derives T [conjunction (q::Γ)] q := .andEL d
        exact .impE (.impE hd hc) hq'
    exact .hyp (by simp)
  · intro h
    exact .impE (.weakening (by simp) h) (conjunction_intro Γ (fun q hq=>.hyp hq))

theorem context_holds_conjunction (M : Model) (n : NEnv M) (s : SEnv M)
    (Γ : List FullFormula) :
    ContextHolds M n s Γ ↔ Holds M n s (conjunction Γ) := by
  induction Γ with
  | nil=>simp [ContextHolds,conjunction,Holds]
  | cons p Γ ih=>
    constructor
    · intro h
      exact ⟨h p (by simp),ih.mp (fun q hq=>h q (List.mem_cons_of_mem _ hq))⟩
    · intro h
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact h.1
      · exact ih.mpr h.2 _ hq

/-- Full local-context completeness, with arbitrary open assumptions
    evaluated at a single environment. -/
theorem literal_context_complete (T : Theory) (Γ : List FullFormula) (p : FullFormula) :
    Derives T Γ p ↔ ∀ M : Model.{0,0},Satisfies M T→∀ n s,
      ContextHolds M n s Γ→Holds M n s p := by
  rw [context_deduction Γ p,literal_complete]
  constructor
  · intro h M hM n s hΓ
    exact h M hM n s ((context_holds_conjunction M n s Γ).mp hΓ)
  · intro h M hM n s hΓ
    exact h M hM n s ((context_holds_conjunction M n s Γ).mpr hΓ)

theorem literal_context_countermodel (T : Theory) (Γ : List FullFormula) (p : FullFormula)
    (h : ¬Derives T Γ p) :
    ∃ M : Model.{0,0},Satisfies M T ∧ ∃ n s,ContextHolds M n s Γ ∧ ¬Holds M n s p := by
  classical
  by_contra! hn
  apply h
  apply (literal_context_complete T Γ p).mpr
  intro M hM n s hΓ
  exact hn M hM n s hΓ

/-- Consistency means an actual model with a supplied two-sort
    environment, excluding vacuous satisfaction via an empty sort. -/
theorem literal_context_consistent_iff_model (T : Theory) (Γ : List FullFormula) :
    ConsistentContext T Γ ↔ ∃ M : Model.{0,0},Satisfies M T ∧ ∃ n s,ContextHolds M n s Γ := by
  constructor
  · intro h
    obtain ⟨M,hM,n,s,hΓ,_⟩:=literal_context_countermodel T Γ .falsum h
    exact ⟨M,hM,n,s,hΓ⟩
  · rintro ⟨M,hM,n,s,hΓ⟩ hd
    exact (literal_context_complete T Γ .falsum).mp hd M hM n s hΓ

/-- Syntactic finite support yields exact arbitrary-open-axiom compactness
    including a common finite local context. -/
theorem literal_context_compactness (T : Theory) (Γ : List FullFormula) :
    ConsistentContext T Γ ↔
    ∀ L : List FullFormula,(∀ p∈L,T p)→ConsistentContext (fun p=>p∈L) Γ := by
  constructor
  · intro h L hL hd
    exact h (derives_mono hL hd)
  · intro h hd
    obtain ⟨L,hL,hD⟩:=derives_finite_support hd
    exact h L hL hD

theorem literal_context_model_compactness (T : Theory) (Γ : List FullFormula) :
    (∃ M : Model.{0,0},Satisfies M T ∧ ∃ n s,ContextHolds M n s Γ) ↔
    ∀ L : List FullFormula,(∀ p∈L,T p)→
      ∃ M : Model.{0,0},Satisfies M (fun p=>p∈L) ∧ ∃ n s,ContextHolds M n s Γ := by
  rw [←literal_context_consistent_iff_model T Γ,literal_context_compactness]
  constructor
  · intro h L hL;exact (literal_context_consistent_iff_model _ Γ).mp (h L hL)
  · intro h L hL;exact (literal_context_consistent_iff_model _ Γ).mpr (h L hL)

end ATG.TwoSorted
#print axioms ATG.TwoSorted.context_deduction
#print axioms ATG.TwoSorted.context_holds_conjunction
#print axioms ATG.TwoSorted.literal_context_complete
#print axioms ATG.TwoSorted.literal_context_countermodel
#print axioms ATG.TwoSorted.literal_context_consistent_iff_model
#print axioms ATG.TwoSorted.literal_context_compactness
#print axioms ATG.TwoSorted.literal_context_model_compactness
