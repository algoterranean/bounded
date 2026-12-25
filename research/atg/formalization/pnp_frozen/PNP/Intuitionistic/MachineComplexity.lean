import PNP.Intuitionistic.ThreeSymbolTM
import PNP.Intuitionistic.SATSeparation
import PNP.Complexity.ClassP

/-! Polynomial deciders in the frozen arithmetic machine encoding correspond
exactly to actual polynomial-time project TMs for the same binary language.
No SAT NP-hardness or P-vs-NP identification is assumed here. -/
namespace PNP.Intuitionistic.SATArithmetic.MachineComplexity

open PNP.TM PNP.Strings PNP.Complexity

def language : PNP.Problems.Language := fun w => SATLanguage (WordCode.code w)

def clockPolynomial : Nat → Polynomial
  | 0 => [1]
  | k + 1 => Polynomial.mul [2, 1] (clockPolynomial k)

theorem clockPolynomial_eval (k n : Nat) : (clockPolynomial k).eval n = (n + 2) ^ k := by
  induction k with
  | zero => simp [clockPolynomial, Polynomial.eval]
  | succ k ih => simp [clockPolynomial, Polynomial.eval_mul, Polynomial.eval, ih, Nat.pow_succ, Nat.mul_comm, Nat.add_comm]

theorem polynomial_clock (p : Polynomial) : ∃ k, ∀ n, Polynomial.eval p n ≤ (n + 2) ^ k := by
  induction p with
  | nil => exact ⟨0, fun _ => by simp [Polynomial.eval]⟩
  | cons a p ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨a + k + 1, fun n => ?_⟩
      have ha : a ≤ (n + 2) ^ (a + k) :=
        Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := a)))
          (Nat.le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) a)
            (Nat.pow_le_pow_right (by omega) (by omega : a ≤ a + k)))
      have hp : Polynomial.eval p n ≤ (n + 2) ^ (a + k) :=
        Nat.le_trans (hk n) (Nat.pow_le_pow_right (by omega) (by omega : k ≤ a + k))
      have h := Nat.add_le_add ha (Nat.mul_le_mul_left n hp)
      change a + n * Polynomial.eval p n ≤ _
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_comm _ n]
      omega

theorem halt_at_bound {n : Nat} {M : TM n} {w : BitString} {time bound : Nat} {b : HaltState}
    (ht : time ≤ bound) (hr : (steps M (initConfig M w) time).state = .halted b) :
    (steps M (initConfig M w) bound).state = .halted b := by
  rw [show bound = time + (bound - time) by omega, steps_add]
  exact stays_halted hr _

theorem PolynomialDecider.valid {e k : Nat} (h : PolynomialDecider e k) : ValidMachine e := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨t, _, hr⟩ := h 1 (by decide)
  rcases hr with ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact execution_invalid hn hr

theorem inP_of_decider {e k : Nat} (h : PolynomialDecider e k) : inP language := by
  obtain ⟨n, p, hp⟩ := MachineDecoding.exists_program (PolynomialDecider.valid h)
  let M := ThreeSymbolTM.machine p
  have run (w : BitString) : ∃ time, time ≤ (w.length + 2) ^ k ∧
      (((steps M (initConfig M w) time).state = .halted .accept ∧ language w) ∨
        ((steps M (initConfig M w) time).state = .halted .reject ∧ ¬ language w)) := by
    obtain ⟨time, ht, hr⟩ := h (WordCode.code w) (WordCode.positive w)
    refine ⟨time, by simpa only [WordCode.length, Nat.add_assoc] using ht, ?_⟩
    rcases hr with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · exact Or.inl ⟨(ThreeSymbolTM.execution_iff hp w .accept time).mp hr, hs⟩
    · exact Or.inr ⟨(ThreeSymbolTM.execution_iff hp w .reject time).mp hr, hs⟩
  refine ⟨n, M, ?_, clockPolynomial k, ?_⟩
  · intro w
    obtain ⟨time, _, hr⟩ := run w
    rcases hr with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · exact ⟨⟨time, .accept, hr⟩, ⟨fun _ => hs, fun _ => ⟨time, hr⟩⟩⟩
    · refine ⟨⟨time, .reject, hr⟩, ⟨?_, fun hL => (hs hL).elim⟩⟩
      rintro ⟨t, ht⟩
      exact (not_accept_and_reject M w t time ht hr).elim
  · intro w
    change ∃ b, (steps M (initConfig M w) ((clockPolynomial k).eval w.length)).state = .halted b
    rw [clockPolynomial_eval]
    obtain ⟨time, ht, hr⟩ := run w
    rcases hr with ⟨hr, _⟩ | ⟨hr, _⟩
    · exact ⟨.accept, halt_at_bound ht hr⟩
    · exact ⟨.reject, halt_at_bound ht hr⟩

def compilerPolynomial (p : Polynomial) : Polynomial :=
  Polynomial.add [4, 7, 1] (Polynomial.scalarMul 4 p)

theorem compilerPolynomial_eval (p : Polynomial) (n : Nat) :
    (compilerPolynomial p).eval n = BlockInput.loadTime n + 4 * Polynomial.eval p n := by
  simp only [compilerPolynomial, Polynomial.eval_add, Polynomial.eval_scalarMul, Polynomial.eval,
    BlockInput.loadTime, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.mul_add]
  omega

theorem decider_of_inP (h : inP language) : ∃ e k, PolynomialDecider e k := by
  obtain ⟨n, M, hd, p, hp⟩ := h
  obtain ⟨k, hk⟩ := polynomial_clock (compilerPolynomial p)
  refine ⟨(TMCompilation.program M).code, k, fun x hx => ?_⟩
  let w := TMCompilation.word x
  have hlen : w.length = bitLength x - 1 := BlockInput.inputWord_length _ _
  have hbase : w.length + 2 = bitLength x + 1 := by
    have hl : 1 ≤ bitLength x := by simp [bitLength, show x ≠ 0 by omega]
    omega
  obtain ⟨b, hb⟩ := hp w
  obtain ⟨time, ht, hr⟩ := TMCompilation.execution M x (p.eval w.length) b hx hb
  refine ⟨time, ?_, ?_⟩
  · have hbnd := hk w.length
    rw [compilerPolynomial_eval, hbase] at hbnd
    rw [← hlen] at ht
    exact Nat.le_trans ht hbnd
  · have he : language w ↔ SATLanguage x := by
      change SATLanguage (WordCode.code (TMCompilation.word x)) ↔ SATLanguage x
      rw [WordCode.code_word hx]
    cases b with
    | accept => exact Or.inl ⟨hr, he.mp ((hd w).2.mp ⟨p.eval w.length, hb⟩)⟩
    | reject =>
        refine Or.inr ⟨hr, ?_⟩
        intro hs
        obtain ⟨t, ht⟩ := (hd w).2.mpr (he.mpr hs)
        exact not_accept_and_reject M w t (p.eval w.length) ht hb

theorem decider_iff_inP : (∃ e k, PolynomialDecider e k) ↔ inP language := by
  constructor
  · rintro ⟨e, k, h⟩; exact inP_of_decider h
  · exact decider_of_inP

theorem sentence_truth_iff_not_inP (ρ : NEnv) : sentence.truth ρ ↔ ¬ inP language := by
  rw [sentence_truth_iff_no_polynomial_decider, decider_iff_inP]

end PNP.Intuitionistic.SATArithmetic.MachineComplexity
