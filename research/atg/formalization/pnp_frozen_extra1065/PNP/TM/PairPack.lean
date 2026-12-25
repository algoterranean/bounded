import PNP.TM.PairCompact
import PNP.TM.BinaryBlockSwap
import PNP.TM.CertificateCopy
import PNP.TM.Subroutine

/-! Move the certificate across the blanks freed by decoding the input.
Those same cells become the working-copy capacity, after the certificate.
The raw self-delimiting pair thus supplies its own required copy workspace. -/

namespace PNP.TM.PairPack

open PNP.Strings PNP.Complexity SegmentScan

def close : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 1, .blank => ⟨.running 2, .mark, .left⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem close_run (cert : BitString) (older : List Symbol) :
    steps close ⟨.running 0, fromRight older (.mark :: cert.map bitToSymbol)⟩ (2 * cert.length + 3) =
      ⟨.halted .accept, BinaryBlockSwap.leftTape cert older []⟩ := by
  have h0 := step_right close 0 .mark .mark (.running 1) older (cert.map bitToSymbol) rfl
  have h1 := scan_right close 1 id (cert.map bitToSymbol) (.mark :: older) [] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.length_map, List.append_nil] at h1
  have h2 := step_left close 1 .blank .mark (.running 2) ((cert.map bitToSymbol).reverse ++ .mark :: older) [] rfl
  have h3 := scan_left close 2 id (cert.map bitToSymbol).reverse (.mark :: older) [.mark] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.length_reverse, List.length_map, List.reverse_reverse] at h3
  have h4 : steps close ⟨.running 2, BinaryBlockSwap.leftTape cert older []⟩ 1 =
      ⟨.halted .accept, BinaryBlockSwap.leftTape cert older []⟩ := rfl
  have ht := chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) h4
  simpa only [show 1 + cert.length + 1 + cert.length + 1 = 2 * cert.length + 3 by omega] using ht

def embed (q : Fin 26) : Fin 28 := ⟨2 + q.val, by omega⟩
def resume : HaltState → MachineState 28
  | .accept => .running 0
  | .reject => .halted .reject

def shift : TM 28 where
  start := 0
  transition := fun q s =>
    if h : 2 ≤ q.val then
      let tr := BinaryBlockSwap.leftMachine.transition ⟨q.val - 2, by omega⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
      | 0, .mark => ⟨.running 1, .mark, .left⟩
      | 1, .blank => ⟨.running (embed BinaryBlockSwap.leftMachine.start), .blank, .right⟩
      | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
      | 1, .mark => ⟨.halted .accept, .mark, .right⟩
      | _, s => ⟨.halted .reject, s, .stay⟩

theorem swap_transition (q : Fin 26) (s : Symbol) :
    shift.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (BinaryBlockSwap.leftMachine.transition q s).nextState,
        (BinaryBlockSwap.leftMachine.transition q s).write, (BinaryBlockSwap.leftMachine.transition q s).move⟩ := by
  simp [shift, embed, show 2 ≤ 2 + q.val by omega]

theorem shift_run (cert : BitString) (gap : Nat) (older later : List Symbol) :
    ∃ k, k ≤ gap * (4 * cert.length + 8) ∧
      steps shift ⟨.running 0, BinaryBlockSwap.leftTape cert (List.replicate gap .blank ++ older) later⟩ k =
        ⟨.running 0, BinaryBlockSwap.leftTape cert older (List.replicate gap .blank ++ later)⟩ := by
  induction gap generalizing later with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ gap ih =>
    have h0 : steps shift ⟨.running 0, BinaryBlockSwap.leftTape cert
        (.blank :: (List.replicate gap .blank ++ older)) later⟩ 2 =
        ⟨.running (embed BinaryBlockSwap.leftMachine.start), BinaryBlockSwap.leftTape cert
          (.blank :: (List.replicate gap .blank ++ older)) later⟩ := rfl
    have h1 := BinaryBlockSwap.left_exact cert .blank (List.replicate gap .blank ++ older) later
    obtain ⟨a, ha, h2⟩ := Subroutine.bounded_run BinaryBlockSwap.leftMachine shift embed resume swap_transition _ _ _ .accept h1
    obtain ⟨b, hb, h3⟩ := ih (.blank :: later)
    have ht := chain (chain h0 h2) h3
    refine ⟨2 + a + b, ?_, ?_⟩
    · simp only [Nat.add_mul, Nat.one_mul]; omega
    · have he : List.replicate gap Symbol.blank ++ .blank :: later = List.replicate (gap + 1) .blank ++ later := by
        rw [List.replicate_succ']; simp
      simpa only [List.replicate_succ, List.cons_append, resume, he] using ht

theorem return_run (input cert : BitString) (older later : List Symbol) :
    steps shift ⟨.running 0, BinaryBlockSwap.leftTape cert ((input.map bitToSymbol).reverse ++ .mark :: older) later⟩
      (input.length + 2) = ⟨.halted .accept, fromRight (.mark :: older)
        (input.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later))⟩ := by
  have h0 := step_left shift 0 .mark .mark (.running 1) ((input.map bitToSymbol).reverse ++ .mark :: older)
    (cert.map bitToSymbol ++ .mark :: later) rfl
  have h1 := scan_left shift 1 id (input.map bitToSymbol).reverse (.mark :: older)
    (.mark :: (cert.map bitToSymbol ++ .mark :: later)) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.length_reverse, List.length_map, List.reverse_reverse] at h1
  have h2 := step_right shift 1 .mark .mark (.halted .accept) older
    (input.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later)) rfl
  simpa only [show 1 + input.length + 1 = input.length + 2 by omega] using chain (chain (i := 1) h0 h1) (j := 1) h2

def finish : TM 31 := seq close shift
def machine : TM 41 := seq PairCompact.rawMachine finish

def outputTape (input cert : BitString) : Tape := CertificateCopy.layout [] input cert 1 [.mark] []

theorem finish_run (input cert : BitString) :
    ∃ k, k ≤ 2 * cert.length + 3 + (input.length + 1) * (4 * cert.length + 8) + input.length + 2 ∧
      steps finish ⟨.running finish.start, PairCompact.outputTape input cert⟩ k =
        ⟨.halted .accept, outputTape input cert⟩ := by
  have h0 := close_run cert (List.replicate (input.length + 1) .blank ++ (input.map bitToSymbol).reverse ++ [.mark])
  obtain ⟨a, ha, h1⟩ := shift_run cert (input.length + 1) ((input.map bitToSymbol).reverse ++ [.mark]) []
  have h2 := return_run input cert [] (List.replicate (input.length + 1) .blank ++ [])
  have ht : steps shift ⟨.running shift.start, BinaryBlockSwap.leftTape cert
      (List.replicate (input.length + 1) .blank ++ (input.map bitToSymbol).reverse ++ [.mark]) []⟩
      (a + (input.length + 2)) = ⟨.halted .accept, outputTape input cert⟩ := by
    simpa [outputTape, CertificateCopy.layout, List.append_assoc] using chain h1 h2
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs close shift _ _ _ (2 * cert.length + 3) (a + (input.length + 2)) .accept h0 ht
  exact ⟨k, by omega, hu⟩

/-- The raw pair supplies the N+1 blank cells needed for the later copy;
the certificate remains between the original input and that destination. -/
theorem raw_run (input cert : BitString) :
    ∃ k, k ≤ 10 * (input.length + 1) * (input.length + cert.length + 3) ∧
      steps machine (initConfig machine (encodeSD input cert)) k = ⟨.halted .accept, outputTape input cert⟩ := by
  obtain ⟨a, ha, h0⟩ := PairCompact.raw_run input cert
  obtain ⟨b, hb, h1⟩ := finish_run input cert
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs PairCompact.rawMachine finish _ _ _ a b .accept h0 h1
  refine ⟨k, ?_, ht⟩
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at ha hb ⊢
  rw [← Nat.mul_assoc input.length 4 cert.length, Nat.mul_comm input.length 4] at hb
  simp only [Nat.mul_assoc] at hb
  omega

theorem raw_reject (raw : BitString) (hp : parseSD raw = none) :
    ∃ k tape, k ≤ raw.length * (raw.length + 5) + 4 ∧
      steps machine (initConfig machine raw) k = ⟨.halted .reject, tape⟩ := by
  obtain ⟨a, tape, ha, ht⟩ := PairCompact.raw_reject raw hp
  obtain ⟨k, hk, hu⟩ := seq_bounded_reject PairCompact.rawMachine finish _ _ a ht
  exact ⟨k, tape, Nat.le_trans hk ha, hu⟩

end PNP.TM.PairPack
