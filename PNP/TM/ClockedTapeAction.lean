import PNP.TM.ReplayClock
import PNP.TM.IndexedTapeStep
import PNP.TM.RemoteTransition

/-! A fixed finite controller carries one of all twelve decoded write/move
instructions through physical clock debit and the indexed tape action.
Success returns a running continuation; clock and position failures reject.
The stored state, certificate, master, and parser fields are exterior data. -/
namespace PNP.TM.ClockedTapeAction
open PNP.Strings SegmentScan Tape Encoding

def write (r : Fin 12) : Symbol := (decodeSymbol (r.val / 3)).getD .blank
def move (r : Fin 12) : Direction := (decodeDir (r.val % 3)).getD .stay
def branch (r : Fin 12) : TM 108 := seq ReplayClock.machine (IndexedTapeStep.machine (fun _ => write r) (move r))
def embed (r : Fin 12) (q : Fin 108) : Fin 1308 := ⟨109 * r.val + q.val, by omega⟩
def done (r : Fin 12) : Fin 1308 := ⟨109 * r.val + 108, by omega⟩
def entry (r : Fin 12) : Fin 1308 := embed r (branch r).start
def resume (r : Fin 12) : HaltState → MachineState 1308
  | .accept => .running (done r)
  | .reject => .halted .reject

def machine : TM 1308 where
  start := entry 0
  transition := fun q s =>
    if h : q.val % 109 < 108 then
      let r : Fin 12 := ⟨q.val / 109, by omega⟩
      let tr := (branch r).transition ⟨q.val % 109, h⟩ s
      ⟨Subroutine.mapState (embed r) (resume r) tr.nextState, tr.write, tr.move⟩
    else ⟨.halted .accept, s, .stay⟩

theorem transition_embed (r : Fin 12) (q : Fin 108) (s : Symbol) :
    machine.transition (embed r q) s =
      ⟨Subroutine.mapState (embed r) (resume r) ((branch r).transition q s).nextState,
        ((branch r).transition q s).write, ((branch r).transition q s).move⟩ := by
  have hd : (109 * r.val + q.val) / 109 = r.val := by omega
  have hm : (109 * r.val + q.val) % 109 = q.val := by omega
  simp only [machine, embed, hm, q.isLt, ↓reduceDIte, hd, Fin.eta]

theorem instruction_write (s : Symbol) (d : Direction) : write (RemoteTransition.instruction s d) = s := by
  simp only [write, RemoteTransition.instruction_write, Option.getD_some]

theorem instruction_move (s : Symbol) (d : Direction) : move (RemoteTransition.instruction s d) = d := by
  simp only [move, RemoteTransition.instruction_move, Option.getD_some]

theorem input_layout (spare index clock gap : Nat) (bits : BitString) (older data : List Symbol) :
    ReplayClock.inputTape spare index clock gap bits older data =
      PositionRegister.layout spare index (ReplayClock.clockFrame clock gap bits older) data := by
  simp [ReplayClock.inputTape, ReplayClock.positionPath, ReplayClock.positionFields, FixedFrameScan.word,
    PositionRegister.layout_eq, fromLeft, fromRight, List.append_assoc]

def time (spare index clock : Nat) (bits : BitString) : Nat :=
  2 * spare + 2 * index + 4 * clock + 8 * bits.length + 21 + IndexedTapeStep.time index

/-- Includes position-boundary rejection. That failure happens after debit
and write, exactly as specified by the existing indexed action. -/
theorem run (r : Fin 12) (spare clock gap : Nat) (bits : BitString)
    (word : List Symbol) (s : Symbol) (older after : List Symbol) :
    ∃ k, k ≤ time spare word.length clock bits ∧
      steps machine ⟨.running (entry r), ReplayClock.inputTape spare word.length (clock + 1) gap bits older (word ++ s :: after)⟩ k =
        ⟨resume r (PositionRegister.outcome (move r) spare word.length),
          PositionRegister.resultTape (move r) spare word.length (ReplayClock.clockFrame clock (gap + 1) bits older)
            (word ++ write r :: after)⟩ := by
  obtain ⟨a, ha, ht⟩ := ReplayClock.run spare word.length clock gap bits older (word ++ s :: after)
  obtain ⟨b, hb, hu⟩ := IndexedTapeStep.run (fun _ => write r) (move r) spare word s
    (ReplayClock.clockFrame clock (gap + 1) bits older) after
  rw [← input_layout] at hu
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs ReplayClock.machine (IndexedTapeStep.machine (fun _ => write r) (move r))
    _ _ _ a b _ ht hu
  obtain ⟨k, hk, hx⟩ := Subroutine.bounded_run (branch r) machine (embed r) (resume r) (transition_embed r) _ _ c _ hv
  exact ⟨k, by unfold time; omega, hx⟩

theorem empty (r : Fin 12) (spare index gap : Nat) (bits : BitString) (older data : List Symbol) :
    ∃ k tape, k ≤ spare + index + 5 ∧
      steps machine ⟨.running (entry r), ReplayClock.inputTape spare index 0 gap bits older data⟩ k =
        ⟨.halted .reject, tape⟩ := by
  obtain ⟨a, tape, ha, ht⟩ := ReplayClock.empty spare index gap bits older data
  obtain ⟨b, hb, hu⟩ := seq_bounded_reject ReplayClock.machine (IndexedTapeStep.machine (fun _ => write r) (move r)) _ _ a ht
  obtain ⟨k, hk, hv⟩ := Subroutine.bounded_run (branch r) machine (embed r) (resume r) (transition_embed r) _ _ b .reject hu
  exact ⟨k, tape, by omega, hv⟩

/-- When the represented move fits, the same finite controller performs
exactly the semantic tape write/move and preserves the position capacity. -/
theorem represented_run (r : Fin 12) (spare clock gap : Nat) (bits : BitString)
    (before : List Symbol) (s : Symbol) (after older semanticOlder : List Symbol)
    (hf : IndexedTapeStep.Fits (move r) spare before after) :
    ∃ k spare' before' s' after', k ≤ time spare before.length clock bits ∧
      spare' + before'.length = spare + before.length ∧
      IndexedTapeStep.view before' s' after' semanticOlder =
        applyMove ((IndexedTapeStep.view before s after semanticOlder).write (write r)) (move r) ∧
      steps machine ⟨.running (entry r), ReplayClock.inputTape spare before.length (clock + 1) gap bits older
        (before.reverse ++ s :: after)⟩ k =
        ⟨.running (done r), ReplayClock.inputTape spare' before'.length clock (gap + 1) bits older
          (before'.reverse ++ s' :: after')⟩ := by
  obtain ⟨a, ha, ht⟩ := ReplayClock.run spare before.length clock gap bits older (before.reverse ++ s :: after)
  obtain ⟨b, spare', before', s', after', hb, hc, hs, hu⟩ :=
    IndexedTapeStep.run_represented (fun _ => write r) (move r) spare before s after
      (ReplayClock.clockFrame clock (gap + 1) bits older) semanticOlder hf
  simp only [IndexedTapeStep.encode, ← input_layout] at hu
  obtain ⟨c, hc', hv⟩ := seq_bounded_runs ReplayClock.machine (IndexedTapeStep.machine (fun _ => write r) (move r))
    _ _ _ a b .accept ht hu
  obtain ⟨k, hk, hx⟩ := Subroutine.bounded_run (branch r) machine (embed r) (resume r) (transition_embed r) _ _ c .accept hv
  exact ⟨k, spare', before', s', after', by unfold time; omega, hc, hs, hx⟩

theorem done_step (r : Fin 12) (tape : Tape) :
    step machine ⟨.running (done r), tape⟩ = ⟨.halted .accept, tape⟩ := by
  have hm : (109 * r.val + 108) % 109 = 108 := by omega
  simp [step, machine, done, hm, Tape.read, Tape.write, applyMove]

end PNP.TM.ClockedTapeAction
