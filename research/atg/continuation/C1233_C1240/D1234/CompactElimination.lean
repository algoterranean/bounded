import Std

namespace D1234

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem length_words (n : Nat) : (words n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_words (w : List Bool) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons b bs ih =>
    cases b <;> simp [words, ih]

theorem words_length_sound (n : Nat) (w : List Bool) (h : w ∈ words n) :
    w.length = n := by
  induction n generalizing w with
  | zero => simpa [words] using h
  | succ n ih =>
    simp only [words, List.mem_append, List.mem_map] at h
    rcases h with ⟨v, hv, hEq⟩ | ⟨v, hv, hEq⟩
    all_goals subst w; simp [ih v hv]

theorem exhaustive_query_correct (R : List Bool → Bool) (n : Nat) :
    (words n).any R = true ↔ ∃ w : List Bool, w.length = n ∧ R w = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, hmem, hw⟩
    exact ⟨w, words_length_sound n w hmem, hw⟩
  · rintro ⟨w, hlen, hw⟩
    exact ⟨w, hlen ▸ mem_words w, hw⟩

def run {State Query : Type} (query : State → Query)
    (step : State → Bool → State) (oracle : Query → Bool)
    (initial : State) : Nat → State
  | 0 => initial
  | j+1 =>
    let s := run query step oracle initial j
    step s (oracle (query s))

theorem adaptive_oracle_elimination {State Query : Type}
    (query : State → Query) (step : State → Bool → State)
    (truth compute : Query → Bool) (correct : ∀ q, compute q = truth q)
    (initial : State) (j : Nat) :
    run query step compute initial j = run query step truth initial j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [run, ih, correct]

theorem combined_failure {Input Alg : Type}
    (algorithms : List Alg) (success : Alg → Input → Bool)
    (failure : ∃ x, algorithms.any (fun a => success a x) = false) :
    ∃ x, ∀ a ∈ algorithms, success a x = false := by
  obtain ⟨x, hx⟩ := failure
  refine ⟨x, ?_⟩
  intro a ha
  have hn := (List.any_eq_false.mp hx) a ha
  cases h : success a x <;> simp_all

theorem linear_core_cost (m L : Nat) :
    2 ^ (L*m) = (2^m)^L := by
  rw [Nat.mul_comm, Nat.pow_mul]

#print axioms length_words
#print axioms mem_words
#print axioms words_length_sound
#print axioms exhaustive_query_correct
#print axioms adaptive_oracle_elimination
#print axioms combined_failure
#print axioms linear_core_cost
end D1234
