import PNP.Complexity.CertificateNavigation
import PNP.TM.ClockedTapeAction

/-! The instruction-carrying clock/action controller on the actual runtime
certificate tape. Its exterior includes the newly decoded state and the
fixed-length certificate queue. No canonical gap is reconstructed. -/
namespace PNP.Complexity.CertificateAction
open PNP.Strings PNP.TM Tape

def exterior (encoded cert : BitString) (state : List Symbol) : List Symbol :=
  InstanceSyntax.descriptionFrame encoded
    ((cert.map bitToSymbol).reverse ++ .mark :: CertificateRoute.sourceFrame encoded state)

theorem input_eq (encoded bits cert : BitString) (spare index clock spent : Nat) (state data : List Symbol) :
    ReplayClock.inputTape spare index clock spent bits (exterior encoded cert state) data =
      CertificateNavigation.runtimeRegisterTape encoded bits cert spare index clock spent state data := by
  rw [ClockedTapeAction.input_layout]
  simp only [CertificateNavigation.runtimeRegisterTape, CertificateNavigation.runtimeFrame,
    ReplayClock.clockFrame, SavedWindow.frame, ClockInputCopy.olderFrame, exterior]

theorem run (r : Fin 12) (encoded bits cert : BitString) (spare clock spent : Nat)
    (before : List Symbol) (s : Symbol) (after state semanticOlder : List Symbol)
    (hf : IndexedTapeStep.Fits (ClockedTapeAction.move r) spare before after) (input : Tape)
    (hp : TapeEquiv input (CertificateNavigation.runtimeRegisterTape encoded bits cert spare before.length (clock + 1) spent
      state (before.reverse ++ s :: after))) :
    ∃ k spare' before' s' after', k ≤ ClockedTapeAction.time spare before.length clock bits ∧
      spare' + before'.length = spare + before.length ∧
      IndexedTapeStep.view before' s' after' semanticOlder =
        applyMove ((IndexedTapeStep.view before s after semanticOlder).write (ClockedTapeAction.write r)) (ClockedTapeAction.move r) ∧
      (steps ClockedTapeAction.machine ⟨.running (ClockedTapeAction.entry r), input⟩ k).state =
        .running (ClockedTapeAction.done r) ∧
      TapeEquiv (steps ClockedTapeAction.machine ⟨.running (ClockedTapeAction.entry r), input⟩ k).tape
        (CertificateNavigation.runtimeRegisterTape encoded bits cert spare' before'.length clock (spent + 1)
          state (before'.reverse ++ s' :: after')) := by
  obtain ⟨k, spare', before', s', after', hk, hc, hs, ht⟩ := ClockedTapeAction.represented_run r spare clock spent bits
    before s after (exterior encoded cert state) semanticOlder hf
  simp only [input_eq] at ht
  have he := steps_TapeEquiv ClockedTapeAction.machine (.running (ClockedTapeAction.entry r)) hp k
  rw [ht] at he
  exact ⟨k, spare', before', s', after', hk, hc, hs, he⟩

theorem empty (r : Fin 12) (encoded bits cert : BitString) (spare index spent : Nat)
    (state data : List Symbol) (input : Tape)
    (hp : TapeEquiv input (CertificateNavigation.runtimeRegisterTape encoded bits cert spare index 0 spent state data)) :
    ∃ k, k ≤ spare + index + 5 ∧
      (steps ClockedTapeAction.machine ⟨.running (ClockedTapeAction.entry r), input⟩ k).state = .halted .reject := by
  obtain ⟨k, tape, hk, ht⟩ := ClockedTapeAction.empty r spare index spent bits (exterior encoded cert state) data
  rw [input_eq] at ht
  have he := steps_TapeEquiv ClockedTapeAction.machine (.running (ClockedTapeAction.entry r)) hp k
  rw [ht] at he
  exact ⟨k, hk, he.1⟩

theorem time_bound (size spare index remaining spent : Nat) (bits : BitString)
    (hc : spare + index ≤ 2 * size + 1) (hl : remaining + spent + bits.length ≤ size) :
    ClockedTapeAction.time spare index remaining bits ≤ 50 * (size + 5) * (size + 5) := by
  have ht := IndexedTapeStep.time_mono (show index ≤ 2 * size + 1 by omega)
  have he : IndexedTapeStep.time (2 * size + 1) = 40 * size * size + 88 * size + 51 := by
    rw [IndexedTapeStep.time_eq]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    simp only [← Nat.mul_assoc]
    omega
  rw [he] at ht
  simp only [ClockedTapeAction.time, Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at ht ⊢
  omega

end PNP.Complexity.CertificateAction
