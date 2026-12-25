import PNP.Complexity.CertificateInit
import PNP.TM.CertificateRoute

/-! The raw-pair initializer supplies the certificate-bearing route.
The immutable instance and remaining physical clock are independent.
Traversal adds one linear certificate term to the original quadratic bound.
-/

namespace PNP.Complexity.CertificateNavigation

open PNP.Strings PNP.TM UniversalBoundedNP

def controlFrame (encoded bits cert : BitString) (clock state : Nat) : List Symbol :=
  SavedWindow.frame bits clock (InstanceSyntax.descriptionFrame encoded
    ((cert.map bitToSymbol).reverse ++ .mark ::
      CertificateRoute.sourceFrame encoded (RetainedStart.stateFrame state)))

def registerTape (encoded bits cert : BitString) (spare index clock : Nat)
    (state data : List Symbol) : Tape :=
  PositionRegister.layout spare index (SavedWindow.frame bits clock
    (InstanceSyntax.descriptionFrame encoded
      ((cert.map bitToSymbol).reverse ++ .mark :: CertificateRoute.sourceFrame encoded state))) data

/-- Spent unary clock cells join the parser gap. The original description
frame and immutable encoded clock remain unchanged. -/
def runtimeFrame (encoded bits cert : BitString) (clock spent : Nat)
    (state : List Symbol) : List Symbol :=
  SavedWindow.frame bits clock (List.replicate spent .blank ++
    InstanceSyntax.descriptionFrame encoded
      ((cert.map bitToSymbol).reverse ++ .mark :: CertificateRoute.sourceFrame encoded state))

def runtimeControlFrame (encoded bits cert : BitString) (clock spent state : Nat) : List Symbol :=
  runtimeFrame encoded bits cert clock spent (RetainedStart.stateFrame state)

def runtimeRegisterTape (encoded bits cert : BitString) (spare index clock spent : Nat)
    (state data : List Symbol) : Tape :=
  PositionRegister.layout spare index (runtimeFrame encoded bits cert clock spent state) data

@[simp] theorem runtime_zero (encoded bits cert : BitString) (spare index clock : Nat)
    (state data : List Symbol) :
    runtimeRegisterTape encoded bits cert spare index clock 0 state data =
      registerTape encoded bits cert spare index clock state data := rfl

@[simp] theorem runtime_control_zero (encoded bits cert : BitString) (clock state : Nat) :
    runtimeControlFrame encoded bits cert clock 0 state = controlFrame encoded bits cert clock state := rfl

theorem runtime_input_eq (L : InstanceNavigation.Layout encoded) (bits cert : BitString)
    (spare index clock spent : Nat) (state data : List Symbol) :
    CertificateRoute.inputTape spare index clock L.bound (L.gap + spent) L.used bits encoded cert L.word state data =
      runtimeRegisterTape encoded bits cert spare index clock spent state data := by
  rw [CertificateRoute.input_layout, runtimeRegisterTape, runtimeFrame, L.shape]
  simp only [MasterRoute.description, ← List.append_assoc, List.replicate_append_replicate]
  rw [Nat.add_comm L.gap spent]

theorem input_eq (L : InstanceNavigation.Layout encoded) (bits cert : BitString) (spare index clock : Nat)
    (state data : List Symbol) :
    CertificateRoute.inputTape spare index clock L.bound L.gap L.used bits encoded cert L.word state data =
      registerTape encoded bits cert spare index clock state data := by
  rw [CertificateRoute.input_layout, registerTape, L.shape]

theorem initial_tape (encoded bits cert : BitString) (clock start : Nat) :
    RegisteredWindow.outputTape bits clock
      (InstanceSyntax.descriptionFrame encoded (CertificateInit.sourceFrame encoded cert start)) =
      registerTape encoded bits cert clock (clock + 1) clock
        (RetainedStart.stateFrame start) (RegisteredWindow.windowData bits clock) := rfl

theorem route_bound_runtime (L : InstanceNavigation.Layout encoded) (bits cert : BitString) (spare index clock spent : Nat)
    (hc : spare + index ≤ 2 * encoded.length + 1) (hl : clock + spent + bits.length ≤ encoded.length) :
    (MasterRoute.path spare index clock bits).length + (L.gap + spent) + L.bound + L.word.length +
      encoded.length + cert.length + L.used + 23 ≤
      71 * (encoded.length + 5) * (encoded.length + 5) + cert.length := by
  have hb := L.route_bound bits spare index (clock + spent) hc hl
  have hq := Nat.mul_le_mul (show 3 ≤ encoded.length + 5 by omega) (show 1 ≤ encoded.length + 5 by omega)
  simp only [Nat.mul_one, Nat.mul_assoc] at hb hq ⊢
  simp only [MasterRoute.path_length] at hb ⊢
  omega

theorem route_bound (L : InstanceNavigation.Layout encoded) (bits cert : BitString) (spare index clock : Nat)
    (hc : spare + index ≤ 2 * encoded.length + 1) (hl : clock + bits.length ≤ encoded.length) :
    (MasterRoute.path spare index clock bits).length + L.gap + L.bound + L.word.length +
      encoded.length + cert.length + L.used + 23 ≤
      71 * (encoded.length + 5) * (encoded.length + 5) + cert.length := by
  simpa only [Nat.add_zero] using
    route_bound_runtime L bits cert spare index clock 0 hc hl

theorem short_bound (length certLength : Nat) (hc : certLength ≤ length * length + length) :
    71 * (length + 5) * (length + 5) + certLength ≤ 72 * (length + 5) * (length + 5) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at ⊢
  omega

theorem visit_run_runtime (L : InstanceNavigation.Layout encoded) (bits cert : BitString) (spare index clock spent : Nat)
    (state data : List Symbol) (hc : spare + index ≤ 2 * encoded.length + 1)
    (hl : clock + spent + bits.length ≤ encoded.length) :
    ∃ k, k ≤ 71 * (encoded.length + 5) * (encoded.length + 5) + cert.length ∧
      steps CertificateRoute.visit ⟨.running CertificateRoute.visit.start,
        runtimeRegisterTape encoded bits cert spare index clock spent state data⟩ k =
        ⟨.halted .accept, CertificateRoute.masterTape spare index clock L.bound (L.gap + spent) L.used
          bits encoded cert L.word state data⟩ := by
  obtain ⟨k, hk, ht⟩ := CertificateRoute.visit_run spare index clock L.bound (L.gap + spent) L.used bits encoded cert
    L.word state data L.bound_five L.safe
  rw [runtime_input_eq] at ht
  exact ⟨k, Nat.le_trans hk (route_bound_runtime L bits cert spare index clock spent hc hl), ht⟩

theorem visit_run (L : InstanceNavigation.Layout encoded) (bits cert : BitString) (spare index clock : Nat)
    (state data : List Symbol) (hc : spare + index ≤ 2 * encoded.length + 1)
    (hl : clock + bits.length ≤ encoded.length) :
    ∃ k, k ≤ 71 * (encoded.length + 5) * (encoded.length + 5) + cert.length ∧
      steps CertificateRoute.visit ⟨.running CertificateRoute.visit.start,
        registerTape encoded bits cert spare index clock state data⟩ k =
        ⟨.halted .accept, CertificateRoute.masterTape spare index clock L.bound L.gap L.used
          bits encoded cert L.word state data⟩ := by
  simpa only [runtime_zero, Nat.add_zero] using
    visit_run_runtime L bits cert spare index clock 0 state data hc hl

/-- This state is independent of the preceding visit; it can be the
newly decoded state, with a different unary length. -/
theorem return_run_runtime (L : InstanceNavigation.Layout encoded) (bits cert : BitString) (spare index clock spent : Nat)
    (state data : List Symbol) (hc : spare + index ≤ 2 * encoded.length + 1)
    (hl : clock + spent + bits.length ≤ encoded.length) :
    ∃ k, k ≤ 71 * (encoded.length + 5) * (encoded.length + 5) + cert.length ∧
      steps CertificateRoute.returnMachine ⟨.running CertificateRoute.returnMachine.start,
        CertificateRoute.masterTape spare index clock L.bound (L.gap + spent) L.used bits encoded cert L.word state data⟩ k =
        ⟨.halted .accept, runtimeRegisterTape encoded bits cert spare index clock spent state data⟩ := by
  obtain ⟨k, hk, ht⟩ := CertificateRoute.return_run spare index clock L.bound (L.gap + spent) L.used bits encoded cert
    L.word state data L.bound_five L.safe
  have hb := route_bound_runtime L bits cert spare index clock spent hc hl
  rw [runtime_input_eq] at ht
  exact ⟨k, by omega, ht⟩

theorem return_run (L : InstanceNavigation.Layout encoded) (bits cert : BitString) (spare index clock : Nat)
    (state data : List Symbol) (hc : spare + index ≤ 2 * encoded.length + 1)
    (hl : clock + bits.length ≤ encoded.length) :
    ∃ k, k ≤ 71 * (encoded.length + 5) * (encoded.length + 5) + cert.length ∧
      steps CertificateRoute.returnMachine ⟨.running CertificateRoute.returnMachine.start,
        CertificateRoute.masterTape spare index clock L.bound L.gap L.used bits encoded cert L.word state data⟩ k =
        ⟨.halted .accept, registerTape encoded bits cert spare index clock state data⟩ := by
  simpa only [runtime_zero, Nat.add_zero] using
    return_run_runtime L bits cert spare index clock 0 state data hc hl

def machine : TM 1066 := seq CertificateInit.machine CertificateRoute.visit
def roundTripMachine : TM 1086 := seq CertificateInit.machine CertificateRoute.machine

/-- An actual raw pair reaches the actual master, with the return address
installed and the certificate still between the master and parser fields. -/
theorem parsed_visit (encoded bits cert : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), [])) :
    ∃ (L : InstanceNavigation.Layout encoded) (k : Nat),
      k ≤ CertificateInit.time encoded.length cert.length +
        71 * (encoded.length + 5) * (encoded.length + 5) + cert.length ∧
      steps machine (initConfig machine (encodeSD encoded cert)) k =
        ⟨.halted .accept, CertificateRoute.masterTape clock (clock + 1) clock L.bound L.gap L.used
          bits encoded cert L.word (RetainedStart.stateFrame M.start.val) (RegisteredWindow.windowData bits clock)⟩ := by
  obtain ⟨L⟩ := InstanceNavigation.parsed_layout encoded bits clock M hp
  obtain ⟨a, ha, h0⟩ := CertificateInit.parsed_run encoded bits cert clock M hp
  rw [initial_tape] at h0
  have hl := InstanceNavigation.parsed_length encoded bits clock M hp
  obtain ⟨b, hb, h1⟩ := visit_run L bits cert clock (clock + 1) clock
    (RetainedStart.stateFrame M.start.val) (RegisteredWindow.windowData bits clock) (by omega) hl
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs CertificateInit.machine CertificateRoute.visit _ _ _ a b .accept h0 h1
  exact ⟨L, k, by omega, ht⟩

theorem parsed_round_trip (encoded bits cert : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), [])) :
    ∃ k, k ≤ CertificateInit.time encoded.length cert.length +
      2 * (71 * (encoded.length + 5) * (encoded.length + 5) + cert.length) ∧
      steps roundTripMachine (initConfig roundTripMachine (encodeSD encoded cert)) k =
        ⟨.halted .accept, RegisteredWindow.outputTape bits clock
          (InstanceSyntax.descriptionFrame encoded (CertificateInit.sourceFrame encoded cert M.start.val))⟩ := by
  obtain ⟨L⟩ := InstanceNavigation.parsed_layout encoded bits clock M hp
  obtain ⟨a, ha, h0⟩ := CertificateInit.parsed_run encoded bits cert clock M hp
  rw [initial_tape] at h0 ⊢
  have hl := InstanceNavigation.parsed_length encoded bits clock M hp
  obtain ⟨b, hb, h1⟩ := CertificateRoute.round_trip clock (clock + 1) clock L.bound L.gap L.used bits encoded cert
    L.word (RetainedStart.stateFrame M.start.val) (RegisteredWindow.windowData bits clock) L.bound_five L.safe
  rw [input_eq] at h1
  have hs := route_bound L bits cert clock (clock + 1) clock (by omega) hl
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs CertificateInit.machine CertificateRoute.machine _ _ _ a b .accept h0 h1
  exact ⟨k, by omega, ht⟩

theorem raw_short_bound (length certLength : Nat) (hc : certLength ≤ length * length + length) :
    CertificateInit.time length certLength + 2 * (71 * (length + 5) * (length + 5) + certLength) ≤
      154000 * (length + 5) * (length + 5) * (length + 5) := by
  have hi := CertificateInit.short_time length certLength hc
  have hr := short_bound length certLength hc
  have hq := Nat.mul_le_mul_left ((length + 5) * (length + 5)) (show 1 ≤ length + 5 by omega)
  simp only [Nat.mul_one, Nat.mul_assoc] at hi hr hq ⊢
  omega

theorem short_parsed_visit (encoded bits cert : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), []))
    (hc : cert.length ≤ encoded.length * encoded.length + encoded.length) :
    ∃ (L : InstanceNavigation.Layout encoded) (k : Nat),
      k ≤ 154000 * (encoded.length + 5) * (encoded.length + 5) * (encoded.length + 5) ∧
      steps machine (initConfig machine (encodeSD encoded cert)) k =
        ⟨.halted .accept, CertificateRoute.masterTape clock (clock + 1) clock L.bound L.gap L.used
          bits encoded cert L.word (RetainedStart.stateFrame M.start.val) (RegisteredWindow.windowData bits clock)⟩ := by
  obtain ⟨L, k, hk, ht⟩ := parsed_visit encoded bits cert clock M hp
  have hb := raw_short_bound encoded.length cert.length hc
  exact ⟨L, k, by omega, ht⟩

theorem short_parsed_round_trip (encoded bits cert : BitString) (clock : Nat) (M : EffNTM n)
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, bits, clock), []))
    (hc : cert.length ≤ encoded.length * encoded.length + encoded.length) :
    ∃ k, k ≤ 154000 * (encoded.length + 5) * (encoded.length + 5) * (encoded.length + 5) ∧
      steps roundTripMachine (initConfig roundTripMachine (encodeSD encoded cert)) k =
        ⟨.halted .accept, RegisteredWindow.outputTape bits clock
          (InstanceSyntax.descriptionFrame encoded (CertificateInit.sourceFrame encoded cert M.start.val))⟩ := by
  obtain ⟨k, hk, ht⟩ := parsed_round_trip encoded bits cert clock M hp
  exact ⟨k, Nat.le_trans hk (raw_short_bound encoded.length cert.length hc), ht⟩

end PNP.Complexity.CertificateNavigation
