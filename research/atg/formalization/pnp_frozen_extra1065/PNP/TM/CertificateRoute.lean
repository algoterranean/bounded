import PNP.TM.MasterRoute

/-! Visit the master through the intervening marked binary certificate.
The existing route reaches the certificate as its nearest binary field.
A physical field crossing then reaches the master. Return reverses these
two operations, preserving the certificate and allowing any exterior state.
-/

namespace PNP.TM.CertificateRoute

open PNP.Strings SegmentScan

def sourceFrame (master : BitString) (state : List Symbol) : List Symbol :=
  (master.map bitToSymbol).reverse ++ .mark :: state

def inputTape (spare index clock bound gap used : Nat) (bits master cert : BitString)
    (word state data : List Symbol) : Tape :=
  MasterRoute.inputTape spare index clock bound gap used bits cert word (sourceFrame master state) data

def continuation (spare index clock bound gap used : Nat) (bits cert : BitString)
    (word data : List Symbol) : List Symbol :=
  cert.map bitToSymbol ++ .mark :: MasterRoute.continuation spare index clock bound gap used bits word data

def masterTape (spare index clock bound gap used : Nat) (bits master cert : BitString)
    (word state data : List Symbol) : Tape :=
  fromRight (.mark :: state) (master.map bitToSymbol ++ .mark ::
    continuation spare index clock bound gap used bits cert word data)

def certificateTape (master cert : BitString) (state later : List Symbol) : Tape :=
  fromRight (.mark :: sourceFrame master state) (cert.map bitToSymbol ++ .mark :: later)

def previous : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, _ => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def next : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .zero | .one => ⟨.running 0, s, .right⟩
    | .mark => ⟨.halted .accept, .mark, .right⟩
    | _ => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem previous_exact (master cert : BitString) (state later : List Symbol) :
    steps previous ⟨.running previous.start, certificateTape master cert state later⟩ (master.length + 3) =
      ⟨.halted .accept, fromRight (.mark :: state)
        (master.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later))⟩ := by
  have h0 : steps previous ⟨.running previous.start, certificateTape master cert state later⟩ 2 =
      ⟨.running 2, fromLeft (sourceFrame master state) (.mark :: (cert.map bitToSymbol ++ .mark :: later))⟩ := by
    have hs : step previous ⟨.running previous.start, certificateTape master cert state later⟩ =
        ⟨.running 1, fromRight (sourceFrame master state) (.mark :: (cert.map bitToSymbol ++ .mark :: later))⟩ := by
      cases cert <;> rfl
    exact chain (i := 1) hs (j := 1) (step_left previous 1 .mark .mark (.running 2)
      (sourceFrame master state) (cert.map bitToSymbol ++ .mark :: later) rfl)
  have h1 := scan_left previous 2 id (master.map bitToSymbol).reverse (.mark :: state)
    (.mark :: (cert.map bitToSymbol ++ .mark :: later)) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h1
  have h2 := step_right previous 2 .mark .mark (.halted .accept) state
    (master.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later)) rfl
  simpa only [show 2 + master.length + 1 = master.length + 3 by omega] using chain (chain h0 h1) (j := 1) h2

theorem next_exact (master cert : BitString) (state later : List Symbol) :
    steps next ⟨.running next.start, fromRight (.mark :: state)
      (master.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later))⟩ (master.length + 1) =
      ⟨.halted .accept, certificateTape master cert state later⟩ := by
  have h0 := scan_right next 0 id (master.map bitToSymbol) (.mark :: state)
    (.mark :: (cert.map bitToSymbol ++ .mark :: later)) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.length_map] at h0
  have h1 := step_right next 0 .mark .mark (.halted .accept) (sourceFrame master state)
    (cert.map bitToSymbol ++ .mark :: later) rfl
  exact chain h0 (j := 1) h1

def visit : TM 24 := seq MasterRoute.visit previous
def returnMachine : TM 20 := seq next MasterRoute.returnMachine
def machine : TM 44 := seq visit returnMachine

theorem input_layout (spare index clock bound gap used : Nat) (bits master cert : BitString)
    (word state data : List Symbol) :
    inputTape spare index clock bound gap used bits master cert word state data =
      PositionRegister.layout spare index (SavedWindow.frame bits clock
        (MasterRoute.description bound gap used word
          ((cert.map bitToSymbol).reverse ++ .mark :: sourceFrame master state))) data := by
  exact MasterRoute.input_layout spare index clock bound gap used bits cert word (sourceFrame master state) data

theorem visit_run (spare index clock bound gap used : Nat) (bits master cert : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ (MasterRoute.path spare index clock bits).length + gap + bound + word.length +
      master.length + cert.length + used + 23 ∧
      steps visit ⟨.running visit.start, inputTape spare index clock bound gap used bits master cert word state data⟩ k =
        ⟨.halted .accept, masterTape spare index clock bound gap used bits master cert word state data⟩ := by
  obtain ⟨a, ha, h0⟩ := MasterRoute.visit_run spare index clock bound gap used bits cert word (sourceFrame master state) data hb hw
  have h1 := previous_exact master cert state (MasterRoute.continuation spare index clock bound gap used bits word data)
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs MasterRoute.visit previous _ _ _ a (master.length + 3) .accept h0 h1
  exact ⟨k, by omega, ht⟩

/-- Return accepts a new exterior state of any length. Neither the state
nor the simulated data is scanned while finding the saved return address. -/
theorem return_run (spare index clock bound gap used : Nat) (bits master cert : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ (MasterRoute.path spare index clock bits).length + gap + bound + word.length +
      master.length + cert.length + used + 19 ∧
      steps returnMachine ⟨.running returnMachine.start,
        masterTape spare index clock bound gap used bits master cert word state data⟩ k =
        ⟨.halted .accept, inputTape spare index clock bound gap used bits master cert word state data⟩ := by
  have h0 := next_exact master cert state (MasterRoute.continuation spare index clock bound gap used bits word data)
  obtain ⟨a, ha, h1⟩ := MasterRoute.return_run spare index clock bound gap used bits cert word (sourceFrame master state) data hb hw
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs next MasterRoute.returnMachine _ _ _ (master.length + 1) a .accept h0 h1
  exact ⟨k, by omega, ht⟩

theorem round_trip (spare index clock bound gap used : Nat) (bits master cert : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ 2 * ((MasterRoute.path spare index clock bits).length + gap + bound + word.length +
      master.length + cert.length + used) + 42 ∧
      steps machine ⟨.running machine.start, inputTape spare index clock bound gap used bits master cert word state data⟩ k =
        ⟨.halted .accept, inputTape spare index clock bound gap used bits master cert word state data⟩ := by
  obtain ⟨a, ha, h0⟩ := visit_run spare index clock bound gap used bits master cert word state data hb hw
  obtain ⟨b, hb, h1⟩ := return_run spare index clock bound gap used bits master cert word state data hb hw
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs visit returnMachine _ _ _ a b .accept h0 h1
  exact ⟨k, by omega, ht⟩

theorem visit_equiv (spare index clock bound gap used : Nat) (bits master cert : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) (input : Tape)
    (hp : Tape.TapeEquiv input (inputTape spare index clock bound gap used bits master cert word state data)) :
    ∃ k, k ≤ (MasterRoute.path spare index clock bits).length + gap + bound + word.length +
      master.length + cert.length + used + 23 ∧
      (steps visit ⟨.running visit.start, input⟩ k).state = .halted .accept ∧
      Tape.TapeEquiv (steps visit ⟨.running visit.start, input⟩ k).tape
        (masterTape spare index clock bound gap used bits master cert word state data) := by
  obtain ⟨k, hk, ht⟩ := visit_run spare index clock bound gap used bits master cert word state data hb hw
  have he := steps_TapeEquiv visit (.running visit.start) hp k
  rw [ht] at he
  exact ⟨k, hk, he⟩

theorem return_equiv (spare index clock bound gap used : Nat) (bits master cert : BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) (input : Tape)
    (hp : Tape.TapeEquiv input (masterTape spare index clock bound gap used bits master cert word state data)) :
    ∃ k, k ≤ (MasterRoute.path spare index clock bits).length + gap + bound + word.length +
      master.length + cert.length + used + 19 ∧
      (steps returnMachine ⟨.running returnMachine.start, input⟩ k).state = .halted .accept ∧
      Tape.TapeEquiv (steps returnMachine ⟨.running returnMachine.start, input⟩ k).tape
        (inputTape spare index clock bound gap used bits master cert word state data) := by
  obtain ⟨k, hk, ht⟩ := return_run spare index clock bound gap used bits master cert word state data hb hw
  have he := steps_TapeEquiv returnMachine (.running returnMachine.start) hp k
  rw [ht] at he
  exact ⟨k, hk, he⟩

end PNP.TM.CertificateRoute
