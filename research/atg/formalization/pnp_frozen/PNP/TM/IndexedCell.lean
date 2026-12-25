import PNP.TM.CountedAccess

/-!
# Read, update, and return from a cell at an on-tape unary index

The 172-state machine carries the observed symbol in finite control while
returning the moving counter. Its output head contains that observed symbol
in place of the counter's right anchor; one transition restores the anchor.
The target is updated by a fixed function on the four-symbol alphabet. All
other data, the unary index, and both exterior frames are preserved exactly.
Counter installation, range validation, and numeric index updates remain
separate from this prepared cell-access contract.
-/

namespace PNP.TM.IndexedCell

open PNP.Strings SegmentScan

def phase (s : Symbol) (p : Fin 35) : Fin 142 :=
  ⟨2 + 35 * Encoding.encodeSymbol s + p.val, by have := Encoding.encodeSymbol_lt s; omega⟩

def embed (s : Symbol) (q : Fin 32) : Fin 142 := phase s ⟨q.val + 2, by omega⟩
def resume (s : Symbol) : HaltState → MachineState 142
  | .accept => .running (phase s 34)
  | .reject => .halted .reject

def returnMachine (f : Symbol → Symbol) : TM 142 where
  start := 0
  transition := fun q s => match q.val with
    | 0 => if s = .mark then ⟨.running 1, .mark, .right⟩ else ⟨.halted .reject, s, .stay⟩
    | 1 => ⟨.running (phase s 0), f s, .left⟩
    | v + 2 =>
      let saved := (Encoding.decodeSymbol (v / 35)).getD .blank
      let p := v % 35
      if h0 : p = 0 then
        if s = .mark then ⟨.running (phase saved 1), .mark, .left⟩ else ⟨.halted .reject, s, .stay⟩
      else if h1 : p = 1 then
        match s with
        | .zero => ⟨.running (phase saved 1), .zero, .left⟩
        | .mark => ⟨.running (embed saved CountedAccess.returnHomeMachine.start), .mark, .stay⟩
        | _ => ⟨.halted .reject, s, .stay⟩
      else if h2 : p < 34 then
        let tr := CountedAccess.returnHomeMachine.transition ⟨p - 2, by omega⟩ s
        ⟨Subroutine.mapState (embed saved) (resume saved) tr.nextState, tr.write, tr.move⟩
      else if s = .mark then ⟨.halted .accept, saved, .stay⟩ else ⟨.halted .reject, s, .stay⟩

private theorem embed_transition (f : Symbol → Symbol) (saved : Symbol) (q : Fin 32) (s : Symbol) :
    (returnMachine f).transition (embed saved q) s =
      ⟨Subroutine.mapState (embed saved) (resume saved) (CountedAccess.returnHomeMachine.transition q s).nextState,
        (CountedAccess.returnHomeMachine.transition q s).write, (CountedAccess.returnHomeMachine.transition q s).move⟩ := by
  have hm : (35 * Encoding.encodeSymbol saved + (q.val + 2)) % 35 = q.val + 2 := by
    cases saved <;> simp only [Encoding.encodeSymbol] <;> omega
  have hd : (35 * Encoding.encodeSymbol saved + (q.val + 2)) / 35 = Encoding.encodeSymbol saved := by
    cases saved <;> simp only [Encoding.encodeSymbol] <;> omega
  have he : 2 + 35 * Encoding.encodeSymbol saved + (q.val + 2) =
      (35 * Encoding.encodeSymbol saved + (q.val + 2)) + 2 := by omega
  simp only [returnMachine, embed, phase, he, hm, hd, Encoding.encodeSymbol_decode, Option.getD_some,
    show ¬ q.val + 2 = 0 by omega, show ¬ q.val + 2 = 1 by omega, show q.val + 2 < 34 by omega,
    ↓reduceDIte, Nat.add_sub_cancel]

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem enter_exact (f : Symbol → Symbol) (used : Nat) (s : Symbol) (left right : List Symbol) :
    steps (returnMachine f) ⟨.running (returnMachine f).start, CountedAccess.layout 0 used left (s :: right)⟩
      (used + 4) =
      ⟨.running (embed s CountedAccess.returnHomeMachine.start), CountedAccess.leftLayout 0 used left (f s :: right)⟩ := by
  let Z := List.replicate used Symbol.zero
  have h0 : steps (returnMachine f)
      ⟨.running (returnMachine f).start, CountedAccess.layout 0 used left (s :: right)⟩ 3 =
      ⟨.running (phase s 1), fromLeft (Z ++ .mark :: left) (.mark :: f s :: right)⟩ := by
    rw [CountedAccess.layout_eq]
    simp only [List.replicate_zero, List.append_nil]
    cases s <;> cases used <;> rfl
  have h1 := scan_left (returnMachine f) (phase s 1) id Z (.mark :: left) (.mark :: f s :: right) (by
    intro a ha; obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha; cases s <;> rfl)
  have h2 : step (returnMachine f)
      ⟨.running (phase s 1), fromRight left (.mark :: (Z ++ .mark :: f s :: right))⟩ =
      ⟨.running (embed s CountedAccess.returnHomeMachine.start), CountedAccess.leftLayout 0 used left (f s :: right)⟩ := by
    simp only [CountedAccess.leftLayout, BinaryBlockSwap.leftTape, CountedAccess.counter,
      List.replicate_zero, List.nil_append, List.map_replicate, bitToSymbol]
    cases s <;> rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, Z] at h1
  have ht := chain (chain h0 h1) (k := 1) h2
  have htime : 3 + used + 1 = used + 4 := by omega
  rwa [htime] at ht

def outputTape (index : Nat) (observed : Symbol) (left right : List Symbol) : Tape :=
  (CountedAccess.layout index 0 left right).write observed

theorem return_run (f : Symbol → Symbol) (word : List Symbol) (s : Symbol) (left right : List Symbol) :
    ∃ k, k ≤ CountedAccess.time word.length 0 + 2 * word.length + 7 ∧
      steps (returnMachine f) ⟨.running (returnMachine f).start,
        CountedAccess.layout 0 word.length (word.reverse ++ left) (s :: right)⟩ k =
        ⟨.halted .accept, outputTape word.length s left (word ++ f s :: right)⟩ := by
  obtain ⟨i, hi, ht⟩ := CountedAccess.return_home word left (f s :: right)
  obtain ⟨j, hj, hu⟩ := Subroutine.bounded_run CountedAccess.returnHomeMachine (returnMachine f)
    (embed s) (resume s) (embed_transition f s) _ _ i .accept ht
  have hfinish : step (returnMachine f)
      ⟨.running (phase s 34), CountedAccess.layout word.length 0 left (word ++ f s :: right)⟩ =
      ⟨.halted .accept, outputTape word.length s left (word ++ f s :: right)⟩ := by
    cases s <;> rfl
  refine ⟨word.length + 4 + j + 1, by omega, ?_⟩
  exact chain (chain (enter_exact f word.length s (word.reverse ++ left) right) hu) (k := 1) hfinish

def machine (f : Symbol → Symbol) : TM 172 := seq CountedAccess.machine (returnMachine f)
def time (index : Nat) : Nat := CountedAccess.editTime index + 1

theorem run (f : Symbol → Symbol) (word : List Symbol) (s : Symbol) (left right : List Symbol) :
    ∃ k, k ≤ time word.length ∧
      steps (machine f) ⟨.running (machine f).start,
        CountedAccess.layout word.length 0 left (word ++ s :: right)⟩ k =
        ⟨.halted .accept, outputTape word.length s left (word ++ f s :: right)⟩ := by
  obtain ⟨i, hi, ht⟩ := CountedAccess.run word 0 left (s :: right)
  simp only [Nat.zero_add] at ht
  obtain ⟨j, hj, hu⟩ := return_run f word s left right
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs CountedAccess.machine (returnMachine f) _ _ _ i j .accept ht hu
  exact ⟨k, by unfold time CountedAccess.editTime; omega, hv⟩

theorem time_eq (index : Nat) : time index = 10 * index * index + 22 * index + 13 := by
  rw [time, CountedAccess.editTime_eq]

theorem time_mono {i j : Nat} (h : i ≤ j) : time i ≤ time j := by
  have hs := Nat.mul_le_mul h h
  rw [time_eq, time_eq]
  simp only [Nat.mul_assoc]
  omega

theorem observed (index : Nat) (s : Symbol) (left right : List Symbol) :
    (outputTape index s left right).head = s := rfl

def restoreMachine : TM 1 where
  start := 0
  transition := fun _ _ => ⟨.halted .accept, .mark, .stay⟩

theorem restore_exact (index : Nat) (s : Symbol) (left right : List Symbol) :
    steps restoreMachine ⟨.running restoreMachine.start, outputTape index s left right⟩ 1 =
      ⟨.halted .accept, CountedAccess.layout index 0 left right⟩ := rfl

theorem output_span (f : Symbol → Symbol) (word : List Symbol) (s : Symbol) (left right : List Symbol) :
    tapeSpan (outputTape word.length s left (word ++ f s :: right)) =
      tapeSpan (CountedAccess.layout word.length 0 left (word ++ s :: right)) := by
  simp [outputTape, CountedAccess.layout_eq, tapeSpan, fromRight, Tape.write]

end PNP.TM.IndexedCell
