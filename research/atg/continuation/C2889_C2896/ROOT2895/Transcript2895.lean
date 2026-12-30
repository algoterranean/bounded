import Mathlib.Algebra.BigOperators.Ring.Finset
namespace ATG.Transcript2895

-- Pairing the per-query rejecting string into one universal challenge.
-- The finite product is represented by a polynomial-size concatenated
-- sequence when each component certificate and the query roster are bounded.
theorem packUniversal {n : Nat} {W R : Fin n → Type}
    (ok : ∀ i, W i → R i → Prop)
    (h : ∀ i, ∃ w : W i, ∀ r : R i, ok i w r) :
    ∃ w : ∀ i, W i, ∀ r : Sigma R, ok r.1 (w r.1) r.2 := by
  classical
  let w : ∀ i, W i := fun i => Classical.choose (h i)
  refine ⟨w, ?_⟩
  intro r
  exact (Classical.choose_spec (h r.1)) r.2

theorem unpackUniversal {n : Nat} {W R : Fin n → Type}
    (ok : ∀ i, W i → R i → Prop)
    (h : ∃ w : ∀ i, W i, ∀ r : Sigma R, ok r.1 (w r.1) r.2) :
    ∀ i, ∃ w : W i, ∀ r : R i, ok i w r := by
  obtain ⟨w, hw⟩ := h
  intro i
  exact ⟨w i, fun r => hw ⟨i,r⟩⟩

-- Actual query at each step depends on the state produced by preceding
-- oracle answers: no nonadaptive-reduction assumption.
def oracleRun {S Q A : Type} (query : S → Q) (step : S → A → S)
    (oracle : Q → A) : Nat → S → S
  | 0,s => s
  | n+1,s => oracleRun query step oracle n (step s (oracle (query s)))

def transcriptRun {S A : Type} (step : S → A → S) : List A → S → S
  | [],s => s
  | a::rest,s => transcriptRun step rest (step s a)

def correctTranscript {S Q A : Type} (query : S → Q) (step : S → A → S)
    (oracle : Q → A) : List A → S → Prop
  | [],_ => True
  | a::rest,s => a=oracle (query s) ∧ correctTranscript query step oracle rest (step s a)

theorem correctRun {S Q A : Type} (query : S → Q) (step : S → A → S)
    (oracle : Q → A) (answers : List A) (s : S)
    (h : correctTranscript query step oracle answers s) :
    transcriptRun step answers s = oracleRun query step oracle answers.length s := by
  induction answers generalizing s with
  | nil => rfl
  | cons a rest ih =>
    have hh : a=oracle (query s) ∧ correctTranscript query step oracle rest (step s a) := h
    simpa [transcriptRun,oracleRun,hh.1] using ih (step s a) hh.2

#print axioms packUniversal
#print axioms unpackUniversal
#print axioms correctRun
end ATG.Transcript2895
