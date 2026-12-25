import PNP.Intuitionistic.SATChecker
import PNP.Intuitionistic.MachineComplexity
import PNP.Complexity.FixedWidthGuess
import PNP.Complexity.Reductions

/-! Actual NTM-based NP membership for the frozen SAT language. Raw input
setup allocates exactly |w|+1 assignment bits; a finite guessing machine
writes them, rewinds, and invokes the proved polynomial-time checker. -/
namespace PNP.Intuitionistic.SATArithmetic.SATNP

open PNP.TM PNP.TM.Tape PNP.Strings PNP.Complexity

def AcceptsFrom {n : Nat} (N : NTM n) (t : Tape) : Prop :=
  ∃ time c, NTM.reachIn N ⟨.running N.start, t⟩ c time ∧ c.state = .halted .accept

theorem seq_accepts {n m : Nat} (A : NTM n) (B : NTM m) (t : Tape) :
    AcceptsFrom (nseq A B) t ↔
      ∃ out, (∃ time, NTM.reachIn A ⟨.running A.start, t⟩ ⟨.halted .accept, out⟩ time) ∧
        AcceptsFrom B out := by
  constructor
  · exact nseq_reachAccept_imp A B ⟨.running A.start, t⟩ ⟨A.start, rfl⟩
  · rintro ⟨out, ha, hb⟩
    exact nseq_reachAccept_of A B ⟨.running A.start, t⟩ out ⟨A.start, rfl⟩ ha hb

private theorem halted_fixed {n : Nat} (M : TM n) (b : HaltState) (t : Tape) (time : Nat) :
    steps M ⟨.halted b, t⟩ time = ⟨.halted b, t⟩ := by
  induction time with
  | zero => rfl
  | succ time ih => rw [steps_succ, ih]; rfl

theorem halt_unique {n : Nat} {M : TM n} {c : Config n} {i j : Nat}
    {a b : HaltState} {ta tb : Tape}
    (ha : steps M c i = ⟨.halted a, ta⟩) (hb : steps M c j = ⟨.halted b, tb⟩) :
    a = b ∧ ta = tb := by
  have h1 : steps M c (i + j) = ⟨.halted a, ta⟩ := by rw [steps_add, ha, halted_fixed]
  have h2 : steps M c (j + i) = ⟨.halted b, tb⟩ := by rw [steps_add, hb, halted_fixed]
  rw [Nat.add_comm j i, h1] at h2
  exact ⟨MachineState.halted.inj (congrArg Config.state h2), congrArg Config.tape h2⟩

theorem det_seq_accepts {n m : Nat} (A : TM n) (B : NTM m) {t out : Tape} {time : Nat}
    (hr : steps A ⟨.running A.start, t⟩ time = ⟨.halted .accept, out⟩) :
    AcceptsFrom (nseq (TM.toNTM A) B) t ↔ AcceptsFrom B out := by
  rw [seq_accepts]
  constructor
  · rintro ⟨other, ⟨j, hj⟩, hb⟩
    have he := (halt_unique ((reachIn_toNTM A _ _ j).mp hj).symm hr).2
    exact he ▸ hb
  · intro hb
    exact ⟨out, ⟨time, (reachIn_toNTM A _ _ time).mpr hr.symm⟩, hb⟩

theorem det_accepts {n : Nat} (M : TM n) {t out : Tape} {time : Nat} {b : HaltState}
    (hr : steps M ⟨.running M.start, t⟩ time = ⟨.halted b, out⟩) :
    AcceptsFrom (TM.toNTM M) t ↔ b = .accept := by
  constructor
  · rintro ⟨j, c, hj, hc⟩
    have he := (reachIn_toNTM M _ _ j).mp hj
    have hf : steps M ⟨.running M.start, t⟩ j = ⟨.halted .accept, c.tape⟩ :=
      he.symm.trans (config_halted_eq hc)
    exact (halt_unique hr hf).1
  · rintro rfl
    exact ⟨time, ⟨.halted .accept, out⟩, (reachIn_toNTM M _ _ time).mpr hr.symm, rfl⟩

def afterGuess : NTM (2 + 3571) := nseq (TM.toNTM FixedWidthGuess.rewind) (TM.toNTM CheckerMachine.machine)
def guessCheck : NTM (2 + (2 + 3571)) := nseq FixedWidthGuess.machine afterGuess
def machine : NTM (28 + (2 + (2 + 3571))) := nseq (TM.toNTM SearchSetup.machine) guessCheck

def tail (w : BitString) : List Symbol := w.map bitToSymbol ++ [.mark]

theorem setup_tape (w : BitString) :
    SearchSetup.outputTape w = FixedWidthGuess.initial (w.length + 1) (tail w) := by
  simp only [SearchSetup.outputTape, FixedWidthGuess.initial, BinaryCounter.bits_zero, tail]

theorem assignment_tape (w guessed : BitString) (hg : guessed.length = w.length + 1) :
    SATSearch.assignmentTape (WordCode.code w) (BinaryCounter.value guessed) =
      BinaryCounter.layout guessed [] (tail w) := by
  simp only [SATSearch.assignmentTape, WordCode.length, WordCode.word_code, ← hg, BinaryCounter.bits_value, tail]

theorem checker_accepts (w : BitString) (a : Nat) (ha : a < 2 ^ (w.length + 1)) :
    AcceptsFrom (TM.toNTM CheckerMachine.machine) (SATSearch.assignmentTape (WordCode.code w) a) ↔
      verify (WordCode.code w) a = true := by
  obtain ⟨time, out, _, hr, _⟩ := SATChecker.polynomial_run (WordCode.code w) a
    (WordCode.positive w) (by simpa only [WordCode.length] using ha)
  rw [det_accepts CheckerMachine.machine hr]
  cases hv : verify (WordCode.code w) a <;> simp

theorem language_iff (w : BitString) : MachineComplexity.language w ↔ ∃ a, verify (WordCode.code w) a = true := by
  simp only [MachineComplexity.language, SATLanguage, sat_truth, ATerm.eval]
  rfl

theorem sound (w : BitString) (h : nAccepts machine w) : MachineComplexity.language w := by
  obtain ⟨setupTime, _, hsetup⟩ := SearchSetup.run w
  have hgc : AcceptsFrom guessCheck (FixedWidthGuess.initial (w.length + 1) (tail w)) := by
    rw [← setup_tape]
    exact (det_seq_accepts SearchSetup.machine guessCheck hsetup).mp h
  obtain ⟨out, ⟨guessTime, hguess⟩, hafter⟩ := (seq_accepts FixedWidthGuess.machine afterGuess _).mp hgc
  obtain ⟨g, hg, rfl⟩ := FixedWidthGuess.accepted (w.length + 1) (tail w) guessTime out hguess
  have hc := (det_seq_accepts FixedWidthGuess.rewind (TM.toNTM CheckerMachine.machine)
    (FixedWidthGuess.rewind_run g (tail w))).mp hafter
  rw [← assignment_tape w g hg] at hc
  have hb : BinaryCounter.value g < 2 ^ (w.length + 1) := by simpa only [hg] using BinaryCounter.value_lt g
  exact (language_iff w).mpr ⟨BinaryCounter.value g, (checker_accepts w _ hb).mp hc⟩

def timePolynomial : Polynomial :=
  Polynomial.add [23, 15, 2] (Polynomial.scalarMul 1000 (MachineComplexity.clockPolynomial 3))

theorem timePolynomial_eval (n : Nat) :
    timePolynomial.eval n = SearchSetup.time n + 2 * (n + 3) + 1000 * (n + 2) ^ 3 := by
  simp only [timePolynomial, Polynomial.eval_add, Polynomial.eval_scalarMul,
    MachineComplexity.clockPolynomial_eval, Polynomial.eval, SearchSetup.time,
    Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_comm]
  omega

theorem accepting_run (w : BitString) (hs : MachineComplexity.language w) :
    ∃ time c, time ≤ timePolynomial.eval w.length ∧
      NTM.reachIn machine (NTM.initConfig machine w) c time ∧ c.state = .halted .accept := by
  obtain ⟨a, ha⟩ := (language_iff w).mp hs
  have hab : a < 2 ^ (w.length + 1) := by
    have hlen := (verify_bounds ha).2
    rw [WordCode.length] at hlen
    exact Nat.lt_of_lt_of_le (lt_two_pow_bitLength a) (Nat.pow_le_pow_right (by decide) hlen)
  let g := BinaryCounter.bits a (w.length + 1)
  have hg : g.length = w.length + 1 := BinaryCounter.bits_length _ _
  have hvalue : BinaryCounter.value g = a := BinaryCounter.value_bits hab
  have htape : SATSearch.assignmentTape (WordCode.code w) a = BinaryCounter.layout g [] (tail w) := by
    rw [← hvalue]
    exact assignment_tape w g hg
  obtain ⟨checkTime, checkOut, htime, hcheck, _⟩ := SATChecker.polynomial_run (WordCode.code w) a
    (WordCode.positive w) (by simpa only [WordCode.length] using hab)
  rw [ha, if_pos rfl, htape] at hcheck
  have htime' : checkTime ≤ 1000 * (w.length + 2) ^ 3 := by
    rw [WordCode.length, show w.length + 1 + 1 = w.length + 2 by omega] at htime
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] using htime
  have hr := nseq_reachAccept_of_bounded (TM.toNTM FixedWidthGuess.rewind) (TM.toNTM CheckerMachine.machine)
    ⟨.running FixedWidthGuess.rewind.start, FixedWidthGuess.cursor g 0 (tail w)⟩
    (BinaryCounter.layout g [] (tail w)) (w.length + 3) (1000 * (w.length + 2) ^ 3)
    ⟨_, rfl⟩ ⟨g.length + 2, by omega,
      (reachIn_toNTM FixedWidthGuess.rewind _ _ _).mpr (FixedWidthGuess.rewind_run g (tail w)).symm⟩
    ⟨checkTime, ⟨.halted .accept, checkOut⟩, htime',
      (reachIn_toNTM CheckerMachine.machine _ _ _).mpr hcheck.symm, rfl⟩
  have hguess := FixedWidthGuess.run g (tail w)
  rw [hg] at hguess
  have hgc := nseq_reachAccept_of_bounded FixedWidthGuess.machine afterGuess
    ⟨.running FixedWidthGuess.machine.start, FixedWidthGuess.initial (w.length + 1) (tail w)⟩
    (FixedWidthGuess.cursor g 0 (tail w)) (w.length + 3) ((w.length + 3) + 1000 * (w.length + 2) ^ 3)
    ⟨_, rfl⟩ ⟨w.length + 1 + 2, by omega, hguess⟩ hr
  obtain ⟨setupTime, hsetupTime, hsetup⟩ := SearchSetup.run w
  rw [setup_tape] at hsetup
  obtain ⟨time, c, ht, hre, hc⟩ := nseq_reachAccept_of_bounded (TM.toNTM SearchSetup.machine) guessCheck
    (NTM.initConfig (TM.toNTM SearchSetup.machine) w)
    (FixedWidthGuess.initial (w.length + 1) (tail w)) (SearchSetup.time w.length)
    ((w.length + 3) + ((w.length + 3) + 1000 * (w.length + 2) ^ 3))
    ⟨_, rfl⟩ ⟨setupTime, hsetupTime, (reachIn_toNTM SearchSetup.machine _ _ _).mpr hsetup.symm⟩ hgc
  exact ⟨time, c, by rw [timePolynomial_eval]; omega, hre, hc⟩

theorem accepts_iff (w : BitString) : nAccepts machine w ↔ MachineComplexity.language w := by
  constructor
  · exact sound w
  · intro h
    obtain ⟨time, c, _, hr, hc⟩ := accepting_run w h
    exact ⟨time, c, hr, hc⟩

theorem language_inNP : inNP MachineComplexity.language := by
  refine ⟨_, machine, accepts_iff, timePolynomial, ?_⟩
  intro w h
  obtain ⟨time, c, ht, hr, hc⟩ := accepting_run w (sound w h)
  exact ⟨time, c, hr, hc, ht⟩

/-- One direction of the standard P-vs-NP identification now follows from
actual NP membership. The reverse needs the still-open NP-hardness proof. -/
theorem PneqNP_of_sentence_truth (ρ : NEnv) (h : sentence.truth ρ) : PneqNP := by
  intro hP
  exact (MachineComplexity.sentence_truth_iff_not_inP ρ).mp h (hP _ language_inNP)

end PNP.Intuitionistic.SATArithmetic.SATNP
