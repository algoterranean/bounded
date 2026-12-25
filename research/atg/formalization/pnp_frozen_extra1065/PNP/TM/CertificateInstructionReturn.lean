import PNP.TM.CertificateRoute
import PNP.TM.Subroutine
import PNP.TM.RemoteTransition

/-! Twelve copies of the certificate-bearing return controller carry the decoded write/move
instruction to the replay anchor. Successful return reaches a running
dispatch state; its default accepting transition is outside that contract. -/

namespace PNP.TM.CertificateInstructionReturn

def embed (r : Fin 12) (q : Fin 20) : Fin 252 := ⟨21 * r.val + q.val, by omega⟩
def done (r : Fin 12) : Fin 252 := ⟨21 * r.val + 20, by omega⟩
def entry (r : Fin 12) : Fin 252 := embed r CertificateRoute.returnMachine.start

def resume (r : Fin 12) : HaltState → MachineState 252
  | .accept => .running (done r)
  | .reject => .halted .reject

def machine : TM 252 where
  start := entry 0
  transition := fun q s =>
    if h : q.val % 21 < 20 then
      let r : Fin 12 := ⟨q.val / 21, by omega⟩
      let tr := CertificateRoute.returnMachine.transition ⟨q.val % 21, h⟩ s
      ⟨Subroutine.mapState (embed r) (resume r) tr.nextState, tr.write, tr.move⟩
    else ⟨.halted .accept, s, .stay⟩

theorem transition_embed (r : Fin 12) (q : Fin 20) (s : Symbol) :
    machine.transition (embed r q) s =
      ⟨Subroutine.mapState (embed r) (resume r) (CertificateRoute.returnMachine.transition q s).nextState,
        (CertificateRoute.returnMachine.transition q s).write, (CertificateRoute.returnMachine.transition q s).move⟩ := by
  have hd : (21 * r.val + q.val) / 21 = r.val := by omega
  have hm : (21 * r.val + q.val) % 21 = q.val := by omega
  simp only [machine, embed, hm, q.isLt, ↓reduceDIte, hd, Fin.eta]

theorem run (r : Fin 12) (spare index clock bound gap used : Nat) (bits master cert : PNP.Strings.BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) :
    ∃ k, k ≤ (MasterRoute.path spare index clock bits).length + gap + bound + word.length + master.length + cert.length + used + 19 ∧
      steps machine ⟨.running (entry r),
        CertificateRoute.masterTape spare index clock bound gap used bits master cert word state data⟩ k =
        ⟨.running (done r), CertificateRoute.inputTape spare index clock bound gap used bits master cert word state data⟩ := by
  obtain ⟨i, hi, ht⟩ := CertificateRoute.return_run spare index clock bound gap used bits master cert word state data hb hw
  obtain ⟨k, hk, hu⟩ := Subroutine.bounded_run CertificateRoute.returnMachine machine (embed r) (resume r)
    (transition_embed r) _ _ i .accept ht
  exact ⟨k, Nat.le_trans hk hi, hu⟩

theorem run_equiv (r : Fin 12) (spare index clock bound gap used : Nat) (bits master cert : PNP.Strings.BitString)
    (word state data : List Symbol) (hb : 5 ≤ bound) (hw : FrameRoutes.Safe word) (input : Tape)
    (hp : Tape.TapeEquiv input (CertificateRoute.masterTape spare index clock bound gap used bits master cert word state data)) :
    ∃ k, k ≤ (MasterRoute.path spare index clock bits).length + gap + bound + word.length + master.length + cert.length + used + 19 ∧
      (steps machine ⟨.running (entry r), input⟩ k).state = .running (done r) ∧
      Tape.TapeEquiv (steps machine ⟨.running (entry r), input⟩ k).tape
        (CertificateRoute.inputTape spare index clock bound gap used bits master cert word state data) := by
  obtain ⟨k, hk, ht⟩ := run r spare index clock bound gap used bits master cert word state data hb hw
  have he := steps_TapeEquiv machine (.running (entry r)) hp k
  rw [ht] at he
  exact ⟨k, hk, he⟩

theorem done_step (r : Fin 12) (tape : Tape) :
    step machine ⟨.running (done r), tape⟩ = ⟨.halted .accept, tape⟩ := by
  have hm : (21 * r.val + 20) % 21 = 20 := by omega
  simp [step, machine, done, hm, Tape.read, Tape.write, applyMove]

end PNP.TM.CertificateInstructionReturn
