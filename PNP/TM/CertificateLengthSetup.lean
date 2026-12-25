import PNP.TM.UnaryLength
import PNP.TM.ProductCounter

/-! Construct an N by (N+1) credit counter from the input itself. Both
marked binary fields are preserved. No supplied numerical bound enters the
machine's finite control. -/
namespace PNP.TM.CertificateLengthSetup
open PNP.Strings SegmentScan

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

def previous : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, s => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .one => ⟨.running 2, .one, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def skip : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .one => ⟨.halted .accept, s, .right⟩
    | _ => ⟨.halted .reject, s, .stay⟩

def clearInner : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .one => ⟨.running 0, .zero, .right⟩
    | .mark => ⟨.halted .accept, s, .right⟩
    | _ => ⟨.halted .reject, s, .stay⟩

def seek : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .one | .zero => ⟨.running 0, s, .right⟩
    | .mark => ⟨.halted .accept, s, .right⟩
    | _ => ⟨.halted .reject, s, .stay⟩

def innerMachine : TM 21 := seq (UnaryLength.seed true) UnaryLength.machine
def outerMachine : TM 22 := seq (seq (UnaryLength.seed false) skip) UnaryLength.machine
def machine : TM 48 := seq (seq (seq (seq innerMachine previous) outerMachine) clearInner) seek

def inputTape (input cert : BitString) (later : List Symbol) : Tape :=
  fromRight [.mark] (input.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later))

def outputTape (input cert : BitString) (later : List Symbol) : Tape :=
  fromRight (.mark :: ((input.map bitToSymbol).reverse ++ .mark ::
    ProductCounter.frame 0 input.length (input.length + 1) 0 [])) (cert.map bitToSymbol ++ .mark :: later)

theorem inner_run (word : BitString) (later : List Symbol) :
    ∃ k, k ≤ 2 * word.length * word.length + 10 * word.length + 9 ∧
      steps innerMachine ⟨.running innerMachine.start, fromRight [.mark] (word.map bitToSymbol ++ .mark :: later)⟩ k =
        ⟨.halted .accept, RemoteRegister.cursor [] (word.length + 1) (word.map bitToSymbol ++ .mark :: later)⟩ := by
  obtain ⟨a, ha, ht⟩ := UnaryLength.run word [] 1 later
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs (UnaryLength.seed true) UnaryLength.machine _ _ _ 6 a .accept
    (UnaryLength.seed_run true _) ht
  refine ⟨k, ?_, ?_⟩
  · simp only [UnaryLength.time, List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.mul_add,
      Nat.mul_assoc, Nat.mul_left_comm word.length 2] at ha ⊢
    omega
  · simpa only [List.nil_append, Nat.add_comm 1] using hu

theorem previous_run (value : Nat) (s : Symbol) (later : List Symbol) :
    steps previous ⟨.running 0, RemoteRegister.cursor [] value (s :: later)⟩ (value + 3) =
      ⟨.halted .accept, fromRight [.mark] (List.replicate value .one ++ .mark :: s :: later)⟩ := by
  have h0 : steps previous ⟨.running 0, RemoteRegister.cursor [] value (s :: later)⟩ 2 =
      ⟨.running 2, fromLeft (List.replicate value .one ++ [.mark]) (.mark :: s :: later)⟩ := by
    cases value <;> rfl
  have h1 := scan_left previous 2 id (List.replicate value .one) [.mark] (.mark :: s :: later) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h1
  have h2 := step_right previous 2 .mark .mark (.halted .accept) [] (List.replicate value .one ++ .mark :: s :: later) rfl
  simpa only [show 2 + value + 1 = value + 3 by omega] using chain (chain h0 h1) (j := 1) h2

theorem outer_run (value : Nat) (later : List Symbol) :
    ∃ k, k ≤ 2 * value * value + 10 * value + 9 ∧
      steps outerMachine ⟨.running outerMachine.start, fromRight [.mark] (List.replicate (value + 1) .one ++ .mark :: later)⟩ k =
        ⟨.halted .accept, RemoteRegister.cursor [] value (List.replicate (value + 1) .one ++ .mark :: later)⟩ := by
  have h0 := UnaryLength.seed_run false (List.replicate (value + 1) .one ++ .mark :: later)
  have h1 : steps skip ⟨.running 0, RemoteRegister.cursor [] 0 (List.replicate (value + 1) .one ++ .mark :: later)⟩ 1 =
      ⟨.halted .accept, RemoteRegister.cursor [true] 0 (List.replicate value .one ++ .mark :: later)⟩ := by rfl
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs (UnaryLength.seed false) skip _ _ _ 4 1 .accept h0 h1
  obtain ⟨b, hb, hu⟩ := UnaryLength.run (List.replicate value true) [true] 0 later
  simp only [List.length_replicate, List.map_replicate, bitToSymbol, List.singleton_append,
    Nat.zero_add, ← List.replicate_succ] at hu
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs (seq (UnaryLength.seed false) skip) UnaryLength.machine _ _ _ a b .accept ht hu
  refine ⟨k, ?_, hv⟩
  simp only [UnaryLength.time, List.length_replicate, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm value 2] at hb ⊢
  omega

theorem clear_run (inner outer : Nat) (later : List Symbol) :
    steps clearInner ⟨.running 0, RemoteRegister.cursor [] outer (List.replicate inner .one ++ .mark :: later)⟩ (inner + 1) =
      ⟨.halted .accept, fromRight (.mark :: (List.replicate inner .zero ++ .mark :: RetainedStart.stateFrame outer)) later⟩ := by
  have h0 := scan_right clearInner 0 (fun _ => .zero) (List.replicate inner .one)
    (.mark :: RetainedStart.stateFrame outer) (.mark :: later) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_replicate, List.reverse_replicate, List.length_replicate] at h0
  have h1 := step_right clearInner 0 .mark .mark (.halted .accept)
    (List.replicate inner .zero ++ .mark :: RetainedStart.stateFrame outer) later rfl
  exact chain h0 (j := 1) h1

theorem seek_run (word : BitString) (older later : List Symbol) :
    steps seek ⟨.running 0, fromRight older (word.map bitToSymbol ++ .mark :: later)⟩ (word.length + 1) =
      ⟨.halted .accept, fromRight (.mark :: ((word.map bitToSymbol).reverse ++ older)) later⟩ := by
  have h0 := scan_right seek 0 id (word.map bitToSymbol) older (.mark :: later) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.length_map] at h0
  exact chain h0 (j := 1) (step_right seek 0 .mark .mark (.halted .accept) _ later rfl)

theorem run (input cert : BitString) (later : List Symbol) :
    ∃ k, k ≤ 4 * input.length * input.length + 23 * input.length + 25 ∧
      steps machine ⟨.running machine.start, inputTape input cert later⟩ k = ⟨.halted .accept, outputTape input cert later⟩ := by
  let R := cert.map bitToSymbol ++ .mark :: later
  let I := input.map bitToSymbol ++ .mark :: R
  obtain ⟨a, ha, ht⟩ := inner_run input R
  have hp : steps previous ⟨.running previous.start, RemoteRegister.cursor [] (input.length + 1) I⟩ (input.length + 4) =
      ⟨.halted .accept, fromRight [.mark] (List.replicate (input.length + 1) .one ++ .mark :: I)⟩ := by
    cases input with
    | nil => exact previous_run 1 .mark R
    | cons b input => exact previous_run _ (bitToSymbol b) _
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs innerMachine previous _ _ _ a (input.length + 4) .accept ht hp
  obtain ⟨c, hc, hv⟩ := outer_run input.length I
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs (seq innerMachine previous) outerMachine _ _ _ b c .accept hu hv
  obtain ⟨e, he, hx⟩ := seq_bounded_runs (seq (seq innerMachine previous) outerMachine) clearInner _ _ _ d
    (input.length + 2) .accept hw (clear_run (input.length + 1) input.length I)
  obtain ⟨k, hk, hy⟩ := seq_bounded_runs (seq (seq (seq innerMachine previous) outerMachine) clearInner) seek _ _ _ e
    (input.length + 1) .accept hx (seek_run input _ R)
  refine ⟨k, ?_, ?_⟩
  · simp only [Nat.mul_assoc] at ha hc ⊢
    omega
  · simpa only [machine, inputTape, outputTape, ProductCounter.frame, ProductCounter.outer,
    List.replicate_zero, List.nil_append, List.append_nil, RetainedStart.stateFrame, I, R] using hy

end PNP.TM.CertificateLengthSetup
