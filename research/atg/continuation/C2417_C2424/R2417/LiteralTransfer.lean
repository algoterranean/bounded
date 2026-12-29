import PaperIIIDeductiveLattice

/-!
A literal old two-sorted proof-system transfer, checked independently
of the large native arithmetic build. It uses the actual frozen
FullFormula, Provable, Satisfies and Holds from TwoSortedProof, not
propositional placeholders for prover or model. The native instantiation
(including the arithmetic countermodels) is in NativeWeakIndependence.lean.
-/
namespace PaperI.Seven.LiteralTransfer
open ATG.TwoSorted ATG.TwoSorted.FullFormula

def IsIndependent (T : Theory) (p : FullFormula) : Prop :=
  ¬Provable T p ∧ ¬Provable T (.not p)

def ProofInclusion (T U : Theory) : Prop :=
  ∀ f, Provable T f → Provable U f

def Extend (T A : Theory) : Theory :=
  fun f => T f ∨ A f

/-- Derivability of each source axiom in the target gives actual proof
    inclusion via the archived derivation substitution. -/
theorem replace_axioms {T U : Theory}
    (h : ∀ f, T f → Provable U f) : ProofInclusion T U := by
  intro f hf
  exact derives_replace h hf

theorem include_with_truth {T U A : Theory}
    (h : ProofInclusion T U) (hA : ∀ f, A f → U f) :
    ProofInclusion (Extend T A) U := by
  apply replace_axioms
  intro f hf
  rcases hf with ht | ha
  · exact h _ (.axiomOf ht)
  · exact .axiomOf (hA f ha)

theorem independent_of_actual_models {T : Theory} {p : FullFormula}
    (M N : Model) (hM : Satisfies M T) (hN : Satisfies N T)
    (nm : NEnv M) (sm : SEnv M) (nn : NEnv N) (sn : SEnv N)
    (positive : Holds M nm sm p) (negative : ¬Holds N nn sn p) :
    IsIndependent T p :=
  actual_independence M N hM hN nm sm nn sn positive negative

/-- No metatheoretic premise about standard truth is required for the
    one-sided negative nonproof once a genuine positive model is supplied. -/
theorem unprovability_neg_of_positive_model {T : Theory} {p : FullFormula}
    (M : Model) (hM : Satisfies M T)
    (n : NEnv M) (s : SEnv M) (h : Holds M n s p) :
    ¬Provable T (.not p) :=
  fun d => theorem_sound d M hM n s h

theorem weak_independent_same_sentence {T U : Theory} {p : FullFormula}
    (N M : Model) (hN : Satisfies N T) (hM : Satisfies M U)
    (nn : NEnv N) (sn : SEnv N) (nm : NEnv M) (sm : SEnv M)
    (negative : ¬Holds N nn sn p) (positive : Holds M nm sm p)
    (h : ProofInclusion T U) : IsIndependent T p :=
  ⟨countermodel_nonproof N hN nn sn negative,
    fun d => unprovability_neg_of_positive_model M hM nm sm positive
      (h _ d)⟩

theorem downward_independent {T U : Theory} {p : FullFormula}
    (h : ProofInclusion T U) (hi : IsIndependent U p) :
    IsIndependent T p :=
  ⟨fun d => hi.1 (h _ d), fun d => hi.2 (h _ d)⟩

#print axioms replace_axioms
#print axioms include_with_truth
#print axioms independent_of_actual_models
#print axioms unprovability_neg_of_positive_model
#print axioms weak_independent_same_sentence
#print axioms downward_independent

end PaperI.Seven.LiteralTransfer
