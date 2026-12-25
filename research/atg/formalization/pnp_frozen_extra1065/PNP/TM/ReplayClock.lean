import PNP.TM.FieldHoleShift
import PNP.TM.CertificateRoute

/-! Spend a replay-clock cell without changing the unary field format.
The spent cell becomes blank and is moved across the remaining clock and
two saved-input fields into the parser gap. Thus clock decreases by one,
gap increases by one, and the replay anchor, data, and exterior stay put. -/
namespace PNP.TM.ReplayClock
open PNP.Strings SegmentScan Tape

def positionFields (spare index : Nat) : List (List Symbol) := [List.replicate index .one, List.replicate spare .zero]
def positionPath (spare index : Nat) : List Symbol := FixedFrameScan.word (positionFields spare index)
def clockFrame (clock gap : Nat) (bits : BitString) (older : List Symbol) : List Symbol :=
  List.replicate clock .one ++ .mark :: (List.replicate bits.length .blank ++ .mark ::
    ((bits.map bitToSymbol).reverse ++ .mark :: (List.replicate gap .blank ++ older)))
def inputTape (spare index clock gap : Nat) (bits : BitString) (older data : List Symbol) : Tape :=
  fromLeft (positionPath spare index ++ .mark :: clockFrame clock gap bits older) data

def spend : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .one => ⟨.halted .accept, .blank, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def seek : TM 3 := FixedFrameScan.leftMachine 2
def enter : TM 5 := seq seek spend
def shift : TM 29 := seq enter (FieldHoleShift.machine 3)
def machine : TM 35 := seq shift (FixedFrameScan.rightMachine 5)

theorem position_clean (spare index : Nat) : FixedFrameScan.Clean (positionFields spare index) := by
  intro field hf s hs
  simp only [positionFields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs <;> decide

theorem seek_run (spare index clock gap : Nat) (bits : BitString) (older data : List Symbol) :
    steps seek ⟨.running seek.start, inputTape spare index clock gap bits older data⟩ (spare + index + 3) =
      ⟨.halted .accept, fromRight (clockFrame clock gap bits older) (.mark :: ((positionPath spare index).reverse ++ data))⟩ := by
  have h := FixedFrameScan.left_exact 2 (positionFields spare index) (clockFrame clock gap bits older) data
    (by simp [positionFields]) (position_clean spare index)
  simpa [seek, inputTape, positionPath, positionFields, FixedFrameScan.word,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def shiftedFields (clock : Nat) (bits : BitString) : List (List Symbol) :=
  [List.replicate clock .one, List.replicate bits.length .blank, (bits.map bitToSymbol).reverse]

theorem fields_clean (clock : Nat) (bits : BitString) : FixedFrameScan.Clean (shiftedFields clock bits) := by
  intro field hf s hs
  simp only [shiftedFields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  all_goals try { obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; decide }
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
  cases b <;> decide

theorem run (spare index clock gap : Nat) (bits : BitString) (older data : List Symbol) :
    ∃ k, k ≤ 2 * spare + 2 * index + 4 * clock + 8 * bits.length + 21 ∧
      steps machine ⟨.running machine.start, inputTape spare index (clock + 1) gap bits older data⟩ k =
        ⟨.halted .accept, inputTape spare index clock (gap + 1) bits older data⟩ := by
  let R := .mark :: ((positionPath spare index).reverse ++ data)
  let F := shiftedFields clock bits
  have h0 := seek_run spare index (clock + 1) gap bits older data
  have h1 : steps spend ⟨.running 0, fromRight (clockFrame (clock + 1) gap bits older) R⟩ 2 =
      ⟨.halted .accept, fromRight (FieldHoleShift.word F ++ (List.replicate gap .blank ++ older)) (.blank :: R)⟩ := by
    simp only [clockFrame, F, shiftedFields, FieldHoleShift.word, List.append_assoc, List.cons_append]
    cases clock <;> rfl
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs seek spend _ _ _ (spare + index + 3) 2 .accept h0 h1
  have h2 := FieldHoleShift.run F (List.replicate gap .blank ++ older) R (by rfl : F.length = 3) (fields_clean clock bits)
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs enter (FieldHoleShift.machine 3) _ _ _ a (3 * (FieldHoleShift.word F).length + 1) .accept ht h2
  let B : List (List Symbol) := [bits.map bitToSymbol, List.replicate bits.length .blank,
    List.replicate clock .one, List.replicate spare .zero, List.replicate index .one]
  have hc : FixedFrameScan.Clean B := by
    intro field hf s hs
    simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> decide
    all_goals obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; decide
  have h3 := FixedFrameScan.right_exact 5 B data (List.replicate (gap + 1) .blank ++ older) (by simp [B]) hc
  have hin : fromRight (.blank :: (List.replicate gap .blank ++ older)) ((FieldHoleShift.word F).reverse ++ R) =
      fromRight (List.replicate (gap + 1) .blank ++ older) (FixedFrameScan.word B ++ .mark :: data) := by
    simp [F, shiftedFields, FieldHoleShift.word, B, R, positionPath, positionFields,
      FixedFrameScan.word, List.reverse_append, List.reverse_cons, List.append_assoc, List.replicate_succ]
  rw [hin] at hu
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs shift (FixedFrameScan.rightMachine 5) _ _ _ b ((FixedFrameScan.word B).length + 1) .accept hu h3
  refine ⟨k, ?_, ?_⟩
  · simp only [F, shiftedFields, FieldHoleShift.word, B, FixedFrameScan.word, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_reverse, List.length_replicate] at hb hk
    omega
  · simpa [inputTape, clockFrame, positionPath, positionFields, B, FixedFrameScan.word,
      List.reverse_cons, List.reverse_append, List.append_assoc, fromRight, fromLeft] using hv

theorem empty (spare index gap : Nat) (bits : BitString) (older data : List Symbol) :
    ∃ k tape, k ≤ spare + index + 5 ∧
      steps machine ⟨.running machine.start, inputTape spare index 0 gap bits older data⟩ k = ⟨.halted .reject, tape⟩ := by
  have h0 := seek_run spare index 0 gap bits older data
  have h1 : steps spend ⟨.running 0, fromRight (clockFrame 0 gap bits older)
      (.mark :: ((positionPath spare index).reverse ++ data))⟩ 2 =
      ⟨.halted .reject, fromRight (List.replicate bits.length .blank ++ .mark ::
        ((bits.map bitToSymbol).reverse ++ .mark :: (List.replicate gap .blank ++ older)))
        (.mark :: .mark :: ((positionPath spare index).reverse ++ data))⟩ := by rfl
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs seek spend _ _ _ (spare + index + 3) 2 .reject h0 h1
  obtain ⟨b, hb, hu⟩ := seq_bounded_reject enter (FieldHoleShift.machine 3) _ _ a ht
  obtain ⟨k, hk, hv⟩ := seq_bounded_reject shift (FixedFrameScan.rightMachine 5) _ _ b hu
  exact ⟨k, _, by omega, hv⟩

theorem route_run (spare index clock bound gap used : Nat) (bits master cert : BitString) (word state data : List Symbol) :
    ∃ k, k ≤ 2 * spare + 2 * index + 4 * clock + 8 * bits.length + 21 ∧
      steps machine ⟨.running machine.start, CertificateRoute.inputTape spare index (clock + 1) bound gap used bits master cert word state data⟩ k =
        ⟨.halted .accept, CertificateRoute.inputTape spare index clock bound (gap + 1) used bits master cert word state data⟩ := by
  obtain ⟨k, hk, ht⟩ := run spare index clock gap bits
    (List.replicate bound .one ++ MasterRoute.middle word ++ TripleMark.delimiter ++
      OuterCounter.frame used 0 ((cert.map bitToSymbol).reverse ++ .mark :: CertificateRoute.sourceFrame master state)) data
  refine ⟨k, hk, ?_⟩
  simpa [inputTape, clockFrame, positionPath, positionFields, CertificateRoute.inputTape, MasterRoute.inputTape,
    MasterRoute.path, MasterRoute.fields, MasterRoute.description, FixedFrameScan.word, List.append_assoc] using ht

theorem route_empty (spare index bound gap used : Nat) (bits master cert : BitString) (word state data : List Symbol) :
    ∃ k tape, k ≤ spare + index + 5 ∧
      steps machine ⟨.running machine.start, CertificateRoute.inputTape spare index 0 bound gap used bits master cert word state data⟩ k =
        ⟨.halted .reject, tape⟩ := by
  obtain ⟨k, tape, hk, ht⟩ := empty spare index gap bits
    (List.replicate bound .one ++ MasterRoute.middle word ++ TripleMark.delimiter ++
      OuterCounter.frame used 0 ((cert.map bitToSymbol).reverse ++ .mark :: CertificateRoute.sourceFrame master state)) data
  refine ⟨k, tape, hk, ?_⟩
  simpa [inputTape, clockFrame, positionPath, positionFields, CertificateRoute.inputTape, MasterRoute.inputTape,
    MasterRoute.path, MasterRoute.fields, MasterRoute.description, FixedFrameScan.word, List.append_assoc] using ht

theorem route_cost_preserved (spare index clock gap : Nat) (bits : BitString) :
    (MasterRoute.path spare index clock bits).length + (gap + 1) =
      (MasterRoute.path spare index (clock + 1) bits).length + gap := by
  simp only [MasterRoute.path_length]; omega

end PNP.TM.ReplayClock
