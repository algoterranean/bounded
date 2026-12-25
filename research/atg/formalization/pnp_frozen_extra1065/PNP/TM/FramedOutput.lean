import PNP.TM.SegmentScan
import PNP.TM.BoundedComposition

/-!
# Append one output bit while preserving a unary register

The head starts and finishes on the left mark of `mark 1^index mark word`.
One reserved blank after the binary output is consumed. Both exterior frames,
the unary register and the previous output are preserved exactly. The bit is
fixed in finite control; the register and output lengths are read from tape.
-/

namespace PNP.TM.FramedOutput

open PNP.Strings SegmentScan

def layout (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) : Tape :=
  fromRight leftFrame (.mark :: (List.replicate index .one ++ .mark ::
    (word.map bitToSymbol ++ List.replicate spare .blank ++ rightFrame)))

def bit (b : Bool) : TM 5 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .mark => ⟨.running 2, .mark, .right⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .right⟩
    | 2, .blank => ⟨.running 3, bitToSymbol b, .left⟩
    | 3, .zero | 3, .one => ⟨.running 3, s, .left⟩
    | 3, .mark => ⟨.running 4, .mark, .left⟩
    | 4, .one => ⟨.running 4, .one, .left⟩
    | 4, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem scan_bits_right (M : TM n) (q : Fin n) (word : BitString)
    (left rest : List Symbol)
    (hq : ∀ b, M.transition q (bitToSymbol b) = ⟨.running q, bitToSymbol b, .right⟩) :
    steps M ⟨.running q, fromRight left (word.map bitToSymbol ++ rest)⟩ word.length =
      ⟨.running q, fromRight ((word.map bitToSymbol).reverse ++ left) rest⟩ := by
  simpa using scan_right M q id (word.map bitToSymbol) left rest (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs
    exact hq b)

theorem scan_bits_left (M : TM n) (q : Fin n) (word : BitString)
    (left rest : List Symbol)
    (hq : ∀ b, M.transition q (bitToSymbol b) = ⟨.running q, bitToSymbol b, .left⟩) :
    steps M ⟨.running q, fromLeft ((word.map bitToSymbol).reverse ++ left) rest⟩ word.length =
      ⟨.running q, fromLeft left (word.map bitToSymbol ++ rest)⟩ := by
  simpa using scan_left M q id (word.map bitToSymbol).reverse left rest (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    exact hq b)

/-- The accepting tape equality includes both frames and the restored cursor.
    No amount of reserved capacity appears in the running time. -/
theorem bit_run (b : Bool) (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    steps (bit b) ⟨.running (bit b).start, layout index word (spare + 1) leftFrame rightFrame⟩
      (2 * index + 2 * word.length + 5) =
      ⟨.halted .accept, layout index (word ++ [b]) spare leftFrame rightFrame⟩ := by
  let source := List.replicate index Symbol.one
  let tail := List.replicate spare Symbol.blank ++ rightFrame
  have hstart := step_right (bit b) 0 .mark .mark (.running 1) leftFrame
    (source ++ .mark :: (word.map bitToSymbol ++ .blank :: tail)) rfl
  have hsource := scan_right (bit b) 1 id source (.mark :: leftFrame)
    (.mark :: (word.map bitToSymbol ++ .blank :: tail)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [source, List.map_id, List.reverse_replicate, List.length_replicate] at hsource
  have hsep := step_right (bit b) 1 .mark .mark (.running 2)
    (source ++ .mark :: leftFrame) (word.map bitToSymbol ++ .blank :: tail) rfl
  have hdest := scan_bits_right (bit b) 2 word (.mark :: (source ++ .mark :: leftFrame))
    (.blank :: tail) (by intro a; cases a <;> rfl)
  have hwrite := step_left (bit b) 2 .blank (bitToSymbol b) (.running 3)
    ((word.map bitToSymbol).reverse ++ .mark :: (source ++ .mark :: leftFrame)) tail rfl
  have hback := scan_bits_left (bit b) 3 word (.mark :: (source ++ .mark :: leftFrame))
    (bitToSymbol b :: tail) (by intro a; cases a <;> rfl)
  have hbackSep := step_fromLeft (bit b) 3 .mark .mark (.running 4)
    (source ++ .mark :: leftFrame) (word.map bitToSymbol ++ bitToSymbol b :: tail) rfl
  have hbackSource := scan_left (bit b) 4 id source (.mark :: leftFrame)
    (.mark :: (word.map bitToSymbol ++ bitToSymbol b :: tail)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [source, List.map_id, List.reverse_replicate, List.length_replicate] at hbackSource
  have hhalt : steps (bit b)
      ⟨.running 4, fromLeft (.mark :: leftFrame)
        (source ++ .mark :: (word.map bitToSymbol ++ bitToSymbol b :: tail))⟩ 1 =
      ⟨.halted .accept, layout index (word ++ [b]) spare leftFrame rightFrame⟩ := by
    simp [steps, step, bit, fromLeft, layout, fromRight, Tape.read, Tape.write,
      applyMove, source, tail, List.map_append, List.append_assoc]
  have hfirst := chain (chain (j := 1) hstart hsource) (k := 1) hsep
  have hnext := chain (chain hfirst hdest) (k := 1) hwrite
  have hreturn := chain (chain hnext hback) (k := 1) hbackSep
  have ht := chain (chain hreturn hbackSource) hhalt
  have htime : 1 + index + 1 + word.length + 1 + word.length + 1 + index + 1 =
      2 * index + 2 * word.length + 5 := by omega
  rw [htime] at ht
  simpa [layout, source, tail, List.replicate_succ, List.append_assoc] using ht

/-- Two fixed bits, used for literal tags, clause boundaries and final tags. -/
def pair (a b : Bool) : TM 10 := seq (bit a) (bit b)

theorem pair_run (a b : Bool) (index : Nat) (word : BitString) (spare : Nat)
    (leftFrame rightFrame : List Symbol) :
    ∃ k, k ≤ 4 * index + 4 * word.length + 12 ∧
      steps (pair a b)
        ⟨.running (pair a b).start, layout index word (spare + 2) leftFrame rightFrame⟩ k =
        ⟨.halted .accept, layout index (word ++ [a, b]) spare leftFrame rightFrame⟩ := by
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs (bit a) (bit b) _ _ _ _ _ .accept
    (bit_run a index word (spare + 1) leftFrame rightFrame)
    (bit_run b index (word ++ [a]) spare leftFrame rightFrame)
  refine ⟨k, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hk
    omega
  · simpa only [pair, Nat.add_assoc, List.append_assoc, List.cons_append,
      List.nil_append] using ht

end PNP.TM.FramedOutput
