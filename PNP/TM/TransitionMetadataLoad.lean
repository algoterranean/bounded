import PNP.TM.TransitionMetadata
import PNP.TM.MarkedFieldCopy

/-! Transfer the three decoded transition fields across the preserved binary
master into the seven-field context bank. A fixed 390-state machine appends the
fields in next-state/write-symbol/direction order and finishes at that bank's
anchor. This is a prepared-layout contract, not a parser of arbitrary input. -/

namespace PNP.TM.TransitionMetadataLoad

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

open PNP.Strings PNP.Complexity FramedOutput
open MarkedFieldOutput FixedFrameScan

def middle (master : BitString) (gap : Nat) : List Symbol :=
  master.map bitToSymbol ++ List.replicate gap .blank

def bridge (q s d : Nat) (master : BitString) (gap : Nat) : List (List Symbol) :=
  unary [q,s,d,0] ++ [middle master gap]

def after0 (s d : Nat) (master : BitString) (gap : Nat) (context : List Nat) :=
  unary [s,d,0] ++ [middle master gap] ++ unary context
def after1 (q d : Nat) (master : BitString) (gap : Nat) (context : List Nat) :=
  unary [d,0] ++ [middle master gap] ++ unary (context ++ [q])
def after2 (q s : Nat) (master : BitString) (gap : Nat) (context : List Nat) :=
  unary [0] ++ [middle master gap] ++ unary (context ++ [q,s])

theorem middle_clean (master : BitString) (gap : Nat) : Clean [middle master gap] := by
  intro f hf x hx
  simp only [List.mem_singleton] at hf
  subst f
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> decide
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
    decide

theorem prefix_clean (q s d : Nat) (master : BitString) (gap : Nat) : Clean (bridge q s d master gap) :=
  clean_append (unary_clean _) (middle_clean _ _)

def load : TM 384 := seq (MarkedFieldCopy.append 0 11)
  (seq (MarkedFieldCopy.append 1 11) (MarkedFieldCopy.append 2 11))
def machine : TM 390 := seq load (rightMachine 5)

def loadRuntime (q s d : Nat) (master : BitString) (gap : Nat) (context : List Nat) (written : Nat) : Nat :=
  MarkedFieldCopy.appendRuntime [] (after0 s d master gap context) q written +
  MarkedFieldCopy.appendRuntime (unary [q]) (after1 q d master gap context) s written +
  MarkedFieldCopy.appendRuntime (unary [q,s]) (after2 q s master gap context) d written

def runtime (q s d : Nat) (master : BitString) (gap : Nat) (context : List Nat) (written : Nat) : Nat :=
  loadRuntime q s d master gap context written + volume (bridge q s d master gap) + 6

def inputTape (q s d : Nat) (master : BitString) (gap : Nat) (context : List Nat)
    (word : BitString) (capacity : Nat) (left right : List Symbol) : Tape :=
  UnaryFieldOutput.tape [q,s,d] 0 master gap left
    (.mark :: UnaryFieldOutput.data context 0 word capacity right)

theorem input_eq (q s d : Nat) (master : BitString) (gap : Nat) (context : List Nat)
    (word : BitString) (capacity : Nat) (left right : List Symbol) :
    inputTape q s d master gap context word capacity left right =
      tape (bridge q s d master gap ++ unary context) (RemoteAdd.suffix 0 word capacity right) left := by
  simp only [tape, data_append, unary_data]
  simp only [inputTape, bridge, data_append, unary, List.map_cons, List.map_nil,
    data, UnaryFieldOutput.tape, UnaryFieldOutput.data, RemoteAdd.suffix, middle,
    List.replicate_zero, List.nil_append, List.append_assoc]

theorem load_run (q s d : Nat) (master : BitString) (gap : Nat) (context : List Nat)
    (word : BitString) (spare : Nat) (left right : List Symbol) (hlen : context.length = 7) :
    ∃ k, k ≤ loadRuntime q s d master gap context word.length ∧
      steps load ⟨.running load.start,
        inputTape q s d master gap context word (q+s+d+spare+4) left right⟩ k =
        ⟨.halted .accept, inputTape q s d master gap (context ++ [q,s,d]) word (spare+1) left right⟩ := by
  have hc0 : Clean (after0 s d master gap context) :=
    clean_append (clean_append (unary_clean _) (middle_clean _ _)) (unary_clean _)
  have hc1 : Clean (after1 q d master gap context) :=
    clean_append (clean_append (unary_clean _) (middle_clean _ _)) (unary_clean _)
  have hc2 : Clean (after2 q s master gap context) :=
    clean_append (clean_append (unary_clean _) (middle_clean _ _)) (unary_clean _)
  have hl0 : (after0 s d master gap context).length = 11 := by
    simp only [after0, List.length_append, unary_length, List.length_cons, List.length_nil, hlen]
  have hl1 : (after1 q d master gap context).length = 11 := by
    simp only [after1, List.length_append, unary_length, List.length_cons, List.length_nil, hlen]
  have hl2 : (after2 q s master gap context).length = 11 := by
    simp only [after2, List.length_append, unary_length, List.length_cons, List.length_nil, hlen]
  obtain ⟨a, ha, ht⟩ := MarkedFieldCopy.append_run [] (after0 s d master gap context) q word
    (s+d+spare+2) left right (unary_clean []) hc0
  obtain ⟨b, hb, hu⟩ := MarkedFieldCopy.append_run (unary [q]) (after1 q d master gap context) s word
    (d+spare+1) left right (unary_clean _) hc1
  obtain ⟨c, hc, hv⟩ := MarkedFieldCopy.append_run (unary [q,s]) (after2 q s master gap context) d word
    spare left right (unary_clean _) hc2
  rw [hl0] at ht
  rw [hl1] at hu
  rw [hl2] at hv
  have hfirst : steps (MarkedFieldCopy.append 0 11)
      ⟨.running (MarkedFieldCopy.append 0 11).start,
        inputTape q s d master gap context word (q+s+d+spare+4) left right⟩ a =
      ⟨.halted .accept, inputTape q s d master gap (context ++ [q]) word (s+d+spare+3) left right⟩ := by
    simpa only [input_eq, bridge, after0, unary_append, unary, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, List.map_append, List.append_assoc, Nat.add_assoc] using ht
  have hsecond : steps (MarkedFieldCopy.append 1 11)
      ⟨.running (MarkedFieldCopy.append 1 11).start,
        inputTape q s d master gap (context ++ [q]) word (s+d+spare+3) left right⟩ b =
      ⟨.halted .accept, inputTape q s d master gap (context ++ [q,s]) word (d+spare+2) left right⟩ := by
    simpa only [input_eq, bridge, after1, unary_append, unary, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, List.map_append, List.append_assoc, Nat.add_assoc] using hu
  have hthird : steps (MarkedFieldCopy.append 2 11)
      ⟨.running (MarkedFieldCopy.append 2 11).start,
        inputTape q s d master gap (context ++ [q,s]) word (d+spare+2) left right⟩ c =
      ⟨.halted .accept, inputTape q s d master gap (context ++ [q,s,d]) word (spare+1) left right⟩ := by
    simpa only [input_eq, bridge, after2, unary_append, unary, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, List.map_append, List.append_assoc, Nat.add_assoc] using hv
  obtain ⟨e, he, hw⟩ := seq_bounded_runs (MarkedFieldCopy.append 1 11) (MarkedFieldCopy.append 2 11)
    _ _ _ b c .accept hsecond hthird
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (MarkedFieldCopy.append 0 11)
    (seq (MarkedFieldCopy.append 1 11) (MarkedFieldCopy.append 2 11)) _ _ _ a e .accept hfirst hw
  exact ⟨k, by simp only [loadRuntime]; omega, hr⟩

theorem run (q s d : Nat) (master : BitString) (gap : Nat) (context : List Nat)
    (word : BitString) (spare : Nat) (left right : List Symbol) (hlen : context.length = 7) :
    ∃ k, k ≤ runtime q s d master gap context word.length ∧
      steps machine ⟨.running machine.start,
        inputTape q s d master gap context word (q+s+d+spare+4) left right⟩ k =
        ⟨.halted .accept, UnaryFieldOutput.tape (context ++ [q,s,d]) 0 word (spare+1)
          (frame (bridge q s d master gap) left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := load_run q s d master gap context word spare left right hlen
  have hn : (bridge q s d master gap).length = 5 := rfl
  have hu := forward_run (bridge q s d master gap)
    (UnaryFieldOutput.data (context ++ [q,s,d]) 0 word (spare+1) right) left (prefix_clean q s d master gap)
  rw [hn] at hu
  have heq : inputTape q s d master gap (context ++ [q,s,d]) word (spare+1) left right =
      tape (bridge q s d master gap) (UnaryFieldOutput.data (context ++ [q,s,d]) 0 word (spare+1) right) left := by
    rw [input_eq]; simp only [tape, data_append, unary_data]
  rw [← heq] at hu
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs load (rightMachine 5) _ _ _ a
    (volume (bridge q s d master gap)+5+1) .accept ht hu
  exact ⟨k, by simp only [runtime]; omega, hr⟩

theorem bridge_volume (q s d : Nat) (master : BitString) (gap : Nat) :
    volume (bridge q s d master gap) = q+s+d+master.length+gap := by
  simp only [bridge, volume_append, unary_volume, List.sum_cons, List.sum_nil,
    volume_cons, middle, List.length_append, List.length_map, List.length_replicate]
  change q+(s+(d+(0+0)))+(master.length+gap+0) = _
  omega

def polynomial : Polynomial := [864,415,48]

theorem runtime_le (q s d : Nat) (master : BitString) (gap : Nat) (context : List Nat) (written n : Nat)
    (h : q+s+d+master.length+gap+context.sum+context.length+written ≤ n) :
    runtime q s d master gap context written ≤ polynomial.eval n := by
  have hmiddle : volume [middle master gap] = master.length+gap := by
    simp [volume, middle]
  have h0 := MarkedFieldCopy.appendRuntime_le [] (after0 s d master gap context) q written (2*n+6) (by
    simp only [after0, volume_append, unary_volume, unary_length, hmiddle, List.sum_cons, List.sum_nil,
      List.length_append, List.length_cons, List.length_nil]
    change 0+0+q+(s+(d+(0+0))+(master.length+gap)+context.sum)+(3+1+context.length)+written ≤ _
    omega)
  have h1 := MarkedFieldCopy.appendRuntime_le (unary [q]) (after1 q d master gap context) s written (2*n+6) (by
    simp only [after1, volume_append, unary_volume, unary_length, hmiddle, List.sum_cons, List.sum_nil,
      List.sum_append_nat, List.length_append, List.length_cons, List.length_nil]
    omega)
  have h2 := MarkedFieldCopy.appendRuntime_le (unary [q,s]) (after2 q s master gap context) d written (2*n+6) (by
    simp only [after2, volume_append, unary_volume, unary_length, hmiddle, List.sum_cons, List.sum_nil,
      List.sum_append_nat, List.length_append, List.length_cons, List.length_nil]
    omega)
  have he : MarkedFieldCopy.appendPolynomial.eval (2*n+6) = 16*n*n+138*n+286 := by
    simp [MarkedFieldCopy.appendPolynomial, Polynomial.eval, Nat.mul_add, Nat.add_mul, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    omega
  rw [he] at h0 h1 h2
  have hp : polynomial.eval n = 48*n*n+415*n+864 := by
    simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  simp only [runtime, loadRuntime, bridge_volume, hp]
  simp only [Nat.mul_assoc] at h0 h1 h2 ⊢
  omega

def decode : TM 1810 := seq TransitionMetadata.machine machine

/-- Decode one actual selected unary field of the master, copy its metadata
to the context bank, and arrive at that bank without changing the master. -/
theorem decode_run (before after : BitString) (code gap : Nat) (context : List Nat)
    (word : BitString) (spare : Nat) (right : List Symbol) (hlen : context.length = 7) :
    ∃ k, k ≤ TransitionMetadata.runtime before.length (code/12)
        (TransitionMetadata.master before code after).length (TransitionMetadata.residue code) +
        runtime (code/12) ((code%12)/3) ((code%12)%3) (TransitionMetadata.master before code after)
          (gap+1) context word.length ∧
      steps decode ⟨.running decode.start,
        TransitionMetadata.inputTape before code after (TransitionMetadata.space (TransitionMetadata.residue code)+gap+1)
          (.mark :: UnaryFieldOutput.data context 0 word (code/12+(code%12)/3+(code%12)%3+spare+4) right)⟩ k =
        ⟨.halted .accept,
          UnaryFieldOutput.tape (context ++ [code/12,(code%12)/3,(code%12)%3]) 0 word (spare+1)
            (frame (bridge (code/12) ((code%12)/3) ((code%12)%3)
              (TransitionMetadata.master before code after) (gap+1)) []) right⟩ := by
  obtain ⟨a, ha, ht⟩ := TransitionMetadata.run_code before after code gap
    (.mark :: UnaryFieldOutput.data context 0 word (code/12+(code%12)/3+(code%12)%3+spare+4) right)
  obtain ⟨b, hb, hu⟩ := run (code/12) ((code%12)/3) ((code%12)%3)
    (TransitionMetadata.master before code after) (gap+1) context word spare [] right hlen
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs TransitionMetadata.machine machine _ _ _ a b .accept ht hu
  exact ⟨k, by omega, hr⟩

end PNP.TM.TransitionMetadataLoad
