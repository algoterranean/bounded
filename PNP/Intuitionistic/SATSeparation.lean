import PNP.Intuitionistic.SATClock

/-! The standard truth condition of the frozen sentence, expressed directly
as nonexistence of a polynomially clocked decider for its actual arithmetic
machine and SAT encodings. Equivalence with Complexity.PneqNP is separate. -/
namespace PNP.Intuitionistic.SATArithmetic

/-- The exponent is fixed for a machine, while the positive word code ranges
over every input. The base is payload length plus two, including empty input. -/
def PolynomialDecider (e k : Nat) : Prop :=
  ∀ x, 1 ≤ x → ∃ time, time ≤ (bitLength x + 1) ^ k ∧
    ((Execution e x 1 time ∧ SATLanguage x) ∨
      (Execution e x 0 time ∧ ¬ SATLanguage x))

theorem goodRun_iff {e k x : Nat} (hx : 1 ≤ x) :
    GoodRun e k x ↔ ∃ time, time ≤ (bitLength x + 1) ^ k ∧
      ((Execution e x 1 time ∧ SATLanguage x) ∨
        (Execution e x 0 time ∧ ¬ SATLanguage x)) := by
  constructor
  · rintro ⟨n, clock, hn, rfl, h⟩
    have he : n + 2 = bitLength x + 1 := by omega
    rcases h with ⟨⟨t, ht, hr⟩, hs⟩ | ⟨⟨t, ht, hr⟩, hs⟩
    · exact ⟨t, by simpa only [he] using ht, Or.inl ⟨hr, hs⟩⟩
    · exact ⟨t, by simpa only [he] using ht, Or.inr ⟨hr, hs⟩⟩
  · rintro ⟨t, ht, h⟩
    have hl : 1 ≤ bitLength x := by simp [bitLength, show x ≠ 0 by omega]
    refine ⟨bitLength x - 1, (bitLength x + 1) ^ k, by omega, by congr 1; omega, ?_⟩
    rcases h with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · exact Or.inl ⟨⟨t, ht, hr⟩, hs⟩
    · exact Or.inr ⟨⟨t, ht, hr⟩, hs⟩

/-- Classical standard-model interpretation only: this does not identify
intuitionistic negation internally with existence of a positive decider. -/
theorem sentence_truth_iff_no_polynomial_decider (ρ : NEnv) :
    sentence.truth ρ ↔ ¬ ∃ e k, PolynomialDecider e k := by
  change (∀ e k, ∃ x, failureAt ρ e k x) ↔ _
  constructor
  · intro hs ⟨e, k, hd⟩
    obtain ⟨x, hx⟩ := hs e k
    obtain ⟨hpos, hfail⟩ := (failureAt_iff ρ e k x).mp hx
    exact hfail ((goodRun_iff hpos).mpr (hd x hpos))
  · intro hn e k
    apply Classical.byContradiction
    intro hfail
    apply hn
    refine ⟨e, k, fun x hx => ?_⟩
    apply (goodRun_iff hx).mp
    apply Classical.byContradiction
    intro hgood
    exact hfail ⟨x, (failureAt_iff ρ e k x).mpr ⟨hx, hgood⟩⟩

end PNP.Intuitionistic.SATArithmetic
