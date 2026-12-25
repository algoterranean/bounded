import PNP.Intuitionistic.RemoteLiteralInterval
import PNP.Intuitionistic.PatternRestore
import PNP.Problems.OneHot

/-! Generate one exact one-hot source pattern using tape-stored prefix/suffix
counts. The 179-state machine emits all negative literals around one positive
literal, terminates the term with 00, and restores its original base register.
Counts, old binary output and exterior frames survive for the next pattern. -/

namespace PNP.Intuitionistic.SATArithmetic.OneHotPatternWriter

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity PNP.Problems

def prefixBits (before base : Nat) : BitString := LiteralInterval.bits false base before
def pivotBits (before base : Nat) : BitString := CNFEncoding.literal ⟨base + before, true⟩
def suffixBits (before after base : Nat) : BitString := LiteralInterval.bits false (base + before + 1) after
def bits (before after base : Nat) : BitString := prefixBits before base ++ pivotBits before base ++ suffixBits before after base ++ [false, false]
def space (before after base : Nat) : Nat :=
  LiteralInterval.space false base before + (base + before + 4) + LiteralInterval.space false (base + before + 1) after + 2

theorem space_eq (before after base : Nat) :
    space before after base = (bits before after base).length + before + after + 1 := by
  simp only [space, bits, prefixBits, pivotBits, suffixBits, LiteralInterval.space,
    List.length_append, List.length_cons, List.length_nil, CNFEncoding.literal_length]
  omega

theorem pattern_split (before after base : Nat) :
    OneHot.pattern base (before + after + 1) before =
      ((List.range before).map fun j => (⟨base + j, false⟩ : CNF.Literal)) ++
      ⟨base + before, true⟩ :: ((List.range after).map fun j => ⟨base + before + 1 + j, false⟩) := by
  have hpre : ((List.range before).map fun j => (⟨base + j, decide (j = before)⟩ : CNF.Literal)) =
      (List.range before).map (fun j => ⟨base + j, false⟩) := by
    apply List.map_congr_left
    intro j hj
    have hne : j ≠ before := by have := List.mem_range.mp hj; omega
    simp [hne]
  have hpost : ((List.range after).map fun j => (⟨base + (before + (j + 1)), decide (before + (j + 1) = before)⟩ : CNF.Literal)) =
      (List.range after).map (fun j => ⟨base + before + 1 + j, false⟩) := by
    apply List.map_congr_left
    intro j _
    have hne : before + (j + 1) ≠ before := by omega
    simp only [hne, decide_false]
    congr 1
    omega
  unfold OneHot.pattern
  rw [show before + after + 1 = before + (after + 1) by omega, List.range_add]
  simp only [List.map_append, List.map_map]
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero, decide_true, Nat.succ_eq_add_one]
  rw [hpre, hpost]

theorem literals_append (a b : CNF.Clause) :
    CNFEncoding.literals (a ++ b) = CNFEncoding.literals a ++ CNFEncoding.literals b := by
  induction a with
  | nil => rfl
  | cons l a ih => simp only [List.cons_append, CNFEncoding.literals, ih, List.append_assoc]

theorem bits_pattern (before after base : Nat) :
    bits before after base = CNFEncoding.clauses [OneHot.pattern base (before + after + 1) before] := by
  rw [pattern_split]
  simp only [CNFEncoding.clauses, literals_append, CNFEncoding.literals, List.append_nil,
    bits, prefixBits, pivotBits, suffixBits, LiteralInterval.bits_list, List.append_assoc]

theorem bits_length_le (before after base n : Nat) (h : base + before + after + 1 ≤ n) :
    (bits before after base).length ≤ n * n + 3 * n + 2 := by
  have hp := SelectorWriter.literals_length_le base before
  have hs := SelectorWriter.literals_length_le (base + before + 1) after
  have hp' := Nat.mul_le_mul_left before (show base + before + 3 ≤ n + 3 by omega)
  have hs' := Nat.mul_le_mul_left after (show base + before + 1 + after + 3 ≤ n + 3 by omega)
  have ht := Nat.mul_le_mul_right (n + 3) (show before + after + 1 ≤ n by omega)
  simp only [Nat.add_mul, Nat.one_mul] at ht
  have hn : n * (n + 3) = n * n + 3 * n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [hn] at ht
  simp only [bits, prefixBits, pivotBits, suffixBits, List.length_append, List.length_cons, List.length_nil,
    CNFEncoding.literal_length, LiteralInterval.bits_length]
  omega

theorem output_length_le (before after base written n : Nat) (h : base + before + after + written + 1 ≤ n) :
    written + (bits before after base).length ≤ n * n + 4 * n + 2 := by
  have ht := bits_length_le before after base n (by omega)
  omega

def finish : TM 65 := seq (pair false false) PatternRestore.machine
def writeSuffix : TM 102 := seq (LiteralInterval.machine false) finish
def writePivot : TM 138 := seq (RemoteLiteralInterval.body true) writeSuffix
def machine : TM 179 := seq (RemoteLiteralInterval.machine false) writePivot

def runtime (before after base written : Nat) : Nat :=
  RemoteLiteralInterval.runtime false base before after written +
  (LiteralStep.runtime (base + before) (written + (prefixBits before base).length) + 2 * after + 4) +
  LiteralInterval.runtime false (base + before + 1) after (written + (prefixBits before base).length + (pivotBits before base).length) +
  (4 * (base + before + 1 + after) + 4 * (written + (prefixBits before base).length + (pivotBits before base).length +
    (suffixBits before after base).length) + 12) +
  PatternRestore.runtime before after base (written + (bits before after base).length)

theorem run (before after base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime before after base word.length ∧
      steps machine ⟨.running machine.start, RemoteAdd.inputTape before after base word
        (space before after base + spare + 1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape before after base (word ++ bits before after base)
          (spare + before + after + 2) left right⟩ := by
  let frame := innerFrame before left
  let back := innerFrame after frame
  let wp := word ++ prefixBits before base
  let wq := wp ++ pivotBits before base
  let ws := wq ++ suffixBits before after base
  let sp := LiteralInterval.space false (base + before + 1) after
  obtain ⟨a, ha, ht⟩ := PatternRestore.run before after base (ws ++ [false, false]) spare left right
  obtain ⟨b, hb, hu⟩ := pair_run false false (base + before + 1 + after) ws (spare + 1) back right
  obtain ⟨c, hc, hcRun⟩ := seq_bounded_runs (pair false false) PatternRestore.machine _ _ _ b a .accept hu ht
  obtain ⟨d, hd, hdRun⟩ := LiteralInterval.run false after (base + before + 1) wq (spare + 2) frame right
  have hcap : spare + 2 + 1 = spare + 1 + 2 := by omega
  rw [hcap] at hdRun
  obtain ⟨e, he, heRun⟩ := seq_bounded_runs (LiteralInterval.machine false) finish _ _ _ d c .accept hdRun hcRun
  obtain ⟨f, hf, hfRun⟩ := RemoteLiteralInterval.body_run true after (base + before) wp (sp + spare + 2) frame right
  have hcap' : sp + spare + 2 + 1 = sp + (spare + 2) + 1 := by omega
  rw [hcap'] at hfRun
  obtain ⟨g, hg, hgRun⟩ := seq_bounded_runs (RemoteLiteralInterval.body true) writeSuffix _ _ _ f e .accept hfRun heRun
  obtain ⟨j, hj, hjRun⟩ := RemoteLiteralInterval.run false before after base word
    (base + before + 4 + (sp + spare + 2)) left right
  have hcap'' : LiteralInterval.space false base before + (base + before + 4 + (sp + spare + 2)) + 1 =
      space before after base + spare + 1 := by simp only [space, sp]; omega
  rw [hcap''] at hjRun
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (RemoteLiteralInterval.machine false) writePivot _ _ _ j g .accept hjRun hgRun
  refine ⟨k, ?_, ?_⟩
  · simp only [wp, wq, ws, List.length_append, List.length_cons, List.length_nil] at ha hb hd hf hj
    simp only [runtime, bits, List.length_append, List.length_cons, List.length_nil]
    simp only [Nat.add_assoc] at ha hb hd hf hj ⊢
    omega
  · simpa only [ws, wq, wp, bits, List.append_assoc] using hr

def sizePolynomial : Polynomial := [2, 6, 1]
def polynomial : Polynomial := Polynomial.add RemoteLiteralInterval.polynomial
  (Polynomial.compose (Polynomial.add LiteralInterval.polynomial (Polynomial.add PatternRestore.polynomial [55, 38, 4])) sizePolynomial)

theorem runtime_le (before after base written n : Nat) (h : base + before + after + written + 1 ≤ n) :
    runtime before after base written ≤ polynomial.eval n := by
  let r := sizePolynomial.eval n
  have hr : r = n * n + 6 * n + 2 := by simp [r, sizePolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  have ho := output_length_le before after base written n h
  have hl : (bits before after base).length = (prefixBits before base).length + (pivotBits before base).length +
      (suffixBits before after base).length + 2 := by simp [bits, Nat.add_assoc]
  have hi : base + before + 1 + after ≤ n := by omega
  have hp := RemoteLiteralInterval.runtime_le false base before after written n (by omega)
  have hq := LiteralStep.runtime_mono (show base + before ≤ r by omega)
    (show written + (prefixBits before base).length ≤ r by omega)
  have hs := LiteralInterval.runtime_le false (base + before + 1) after
    (written + (prefixBits before base).length + (pivotBits before base).length) r (by omega)
  have ht := PatternRestore.runtime_le before after base (written + (bits before after base).length) r (by omega)
  have he : Polynomial.eval [55, 38, 4] r = LiteralStep.runtime r r + 10 * r + 16 := by
    have h4 : r * (r * 4) = 4 * (r * r) := by simp [Nat.mul_comm, Nat.mul_left_comm]
    simp only [Polynomial.eval, LiteralStep.runtime, Nat.mul_add, Nat.mul_zero, Nat.add_zero,
      Nat.mul_assoc, h4]
    omega
  have hx : 2 * after + 4 + (4 * (base + before + 1 + after) +
      4 * (written + (prefixBits before base).length + (pivotBits before base).length + (suffixBits before after base).length) + 12) ≤
        10 * r + 16 := by omega
  rw [polynomial, Polynomial.eval_add, Polynomial.eval_compose, Polynomial.eval_add, Polynomial.eval_add]
  change runtime before after base written ≤ RemoteLiteralInterval.polynomial.eval n +
    (LiteralInterval.polynomial.eval r + (PatternRestore.polynomial.eval r + Polynomial.eval [55, 38, 4] r))
  rw [he, runtime]
  omega

theorem run_blank_tail (before after base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime before after base word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape before after base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape before after base (word ++ bits before after base) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run before after base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteAdd.input_blank_tail _ _ _ _ (space before after base + 0 + 1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.OneHotPatternWriter
