import PNP.Intuitionistic.SourceLiteral
import PNP.Intuitionistic.GuardWriter
import PNP.TM.SourceSpanLoad

/-!
# Read and emit one guard within a binary source stream

Unread source bits lie between the current literal and a marked workspace.
The 245-state machine reaches that workspace, loads the current index,
emits its guard and restores the source. Its 248-state advancing variant
then moves to the next source tag. Source length and signs are tape data.
-/

namespace PNP.Intuitionistic.SATArithmetic.StreamGuard

open PNP.Strings PNP.TM PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend
open PNP.TM.Tape PNP.Complexity PNP.Problems

def registers (selector old : Nat) (word : BitString) (capacity : Nat) (right : List Symbol) : List Symbol :=
  RemoteAdd.suffix selector [] 0 (RemoteAdd.suffix old word capacity right)

def cursor (source : BitString) (selector old : Nat) (word : BitString) (capacity : Nat)
    (left right : List Symbol) : Tape :=
  fromRight left (source.map bitToSymbol ++ .mark :: registers selector old word capacity right)

def inputTape (positive : Bool) (index : Nat) (unread : BitString) (selector old : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) : Tape :=
  SourceLiteral.inputTail positive index (SourceSpanAdd.suffix unread selector old word capacity right) left

theorem input_encoding (l : CNF.Literal) (unread : BitString) (selector old : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    inputTape l.positive l.index unread selector old word capacity left right =
      cursor (CNFEncoding.literal l ++ unread) selector old word capacity left right := by
  rcases l with ⟨index, positive⟩
  cases positive <;> simp [inputTape, SourceLiteral.inputTail, SourceSpanAdd.suffix, cursor, registers,
    CNFEncoding.literal, VerifierToken.tag, PrefixCode.encodeNat, List.map_replicate, bitToSymbol, List.append_assoc]

def guardTail (positive : Bool) : TM 65 := seq (GuardWriter.machine positive) BinarySpan.outward
def guard (positive : Bool) : TM 67 := seq BinarySpan.inward (guardTail positive)
def tail (positive : Bool) : TM 69 := seq (guard positive) (SourceLiteral.restore positive)
def loaded (positive : Bool) : TM 118 := seq SourceSpanLoad.machine (tail positive)
def branch (positive : Bool) : TM 122 := seq (SourceLiteral.prepare positive) (loaded positive)

theorem guard_run (positive : Bool) (unread : BitString) (selector index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ GuardWriter.runtime selector index word.length + 2 * unread.length + 4 ∧
      steps (guard positive) ⟨.running (guard positive).start,
        SourceSpanAdd.workspace unread selector index word (selector + index + 8 + spare + 1) left right⟩ k =
        ⟨.halted .accept, SourceSpanAdd.workspace unread selector index
          (word ++ GuardWriter.clause selector index positive) (spare + 1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := GuardWriter.run positive selector index word spare (BinarySpan.frame unread left) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs (GuardWriter.machine positive) BinarySpan.outward _ _ _ a (unread.length + 2) .accept ht
    (BinarySpan.outward_run unread (registers selector index (word ++ GuardWriter.clause selector index positive) (spare + 1) right) left)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs BinarySpan.inward (guardTail positive) _ _ _ (unread.length + 2) b .accept
    (BinarySpan.inward_run unread (registers selector index word (selector + index + 8 + spare + 1) right) left) hu
  exact ⟨k, by omega, hr⟩

def embed (positive : Bool) (q : Fin 122) : Fin 245 :=
  if positive then ⟨122 + q.val, by omega⟩ else ⟨q.val, by omega⟩

def machine : TM 245 where
  start := 244
  transition := fun q s =>
    if h : q.val < 122 then
      let tr := (branch false).transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState (embed false) MachineState.halted tr.nextState, tr.write, tr.move⟩
    else if h' : q.val < 244 then
      let tr := (branch true).transition ⟨q.val - 122, by omega⟩ s
      ⟨Subroutine.mapState (embed true) MachineState.halted tr.nextState, tr.write, tr.move⟩
    else match s with
    | .zero => ⟨.running (embed true (branch true).start), .zero, .stay⟩
    | .one => ⟨.running (embed false (branch false).start), .one, .stay⟩
    | _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (positive : Bool) (q : Fin 122) (s : Symbol) :
    machine.transition (embed positive q) s =
      ⟨Subroutine.mapState (embed positive) MachineState.halted ((branch positive).transition q s).nextState,
        ((branch positive).transition q s).write, ((branch positive).transition q s).move⟩ := by
  cases positive
  · simp [machine, embed, q.isLt]
  · simp [machine, embed, show ¬ 122 + q.val < 122 by omega, show 122 + q.val < 244 by omega]

def runtime (index remaining selector old written : Nat) : Nat :=
  SourceSpanLoad.runtime index remaining selector old written + GuardWriter.runtime selector index written +
    3 * index + 2 * remaining + 11

theorem branch_run (positive : Bool) (index : Nat) (unread : BitString) (selector old : Nat)
    (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k + 1 ≤ runtime index unread.length selector old word.length ∧
      steps (branch positive) ⟨.running (branch positive).start,
        inputTape positive index unread selector old word (2 * index + selector + 8 + spare + 1) left right⟩ k =
        ⟨.halted .accept, inputTape positive index unread selector index
          (word ++ GuardWriter.clause selector index positive) (spare + old + 1) left right⟩ := by
  let firstFrame := bitToSymbol (!positive) :: left
  let middleFrame := innerFrame index firstFrame
  obtain ⟨a, ha, ht⟩ := SourceSpanLoad.run index unread selector old word (selector + index + 8 + spare) firstFrame right
  have hm : selector + index + 8 + spare + old + 1 = selector + index + 8 + (spare + old) + 1 := by omega
  rw [hm] at ht
  obtain ⟨b, hb, hu⟩ := guard_run positive unread selector index word (spare + old) middleFrame right
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs (guard positive) (SourceLiteral.restore positive) _ _ _ b (index + 2) .accept hu
    (SourceLiteral.restore_tail positive index
      (SourceSpanAdd.suffix unread selector index (word ++ GuardWriter.clause selector index positive) (spare + old + 1) right) left)
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs SourceSpanLoad.machine (tail positive) _ _ _ a c .accept ht hv
  have hcap : index + (selector + index + 8 + spare) + 1 = 2 * index + selector + 8 + spare + 1 := by omega
  rw [hcap] at hw
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (SourceLiteral.prepare positive) (loaded positive)
    _ _ _ (2 * index + 4) d .accept
    (SourceLiteral.prepare_tail positive index
      (SourceSpanAdd.suffix unread selector old word (2 * index + selector + 8 + spare + 1) right) left) hw
  exact ⟨k, by simp only [runtime]; omega, hr⟩

theorem run (l : CNF.Literal) (unread : BitString) (selector old : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime l.index unread.length selector old word.length ∧
      steps machine ⟨.running machine.start,
        cursor (CNFEncoding.literal l ++ unread) selector old word (2 * l.index + selector + 8 + spare + 1) left right⟩ k =
        ⟨.halted .accept, cursor (CNFEncoding.literal l ++ unread) selector l.index
          (word ++ GuardWriter.clause selector l.index l.positive) (spare + old + 1) left right⟩ := by
  obtain ⟨a, ha, ht⟩ := branch_run l.positive l.index unread selector old word spare left right
  obtain ⟨b, hb, hu⟩ := Subroutine.bounded_run (branch l.positive) machine (embed l.positive) MachineState.halted
    (embedded_transition l.positive) _ _ _ .accept ht
  have hs : steps machine ⟨.running machine.start,
      inputTape l.positive l.index unread selector old word (2 * l.index + selector + 8 + spare + 1) left right⟩ 1 =
      ⟨.running (embed l.positive (branch l.positive).start),
        inputTape l.positive l.index unread selector old word (2 * l.index + selector + 8 + spare + 1) left right⟩ := by
    rcases l with ⟨index, positive⟩; cases positive <;> rfl
  refine ⟨1 + b, by omega, ?_⟩
  have hr := chain hs hu
  simpa only [input_encoding] using hr

def advancing : TM 248 := seq machine SourceLiteral.skip
def stepRuntime (index remaining selector old written : Nat) : Nat :=
  runtime index remaining selector old written + index + 3

theorem step_run (l : CNF.Literal) (unread : BitString) (selector old : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ stepRuntime l.index unread.length selector old word.length ∧
      steps advancing ⟨.running advancing.start,
        cursor (CNFEncoding.literal l ++ unread) selector old word (2 * l.index + selector + 8 + spare + 1) left right⟩ k =
        ⟨.halted .accept, cursor unread selector l.index
          (word ++ GuardWriter.clause selector l.index l.positive) (spare + old + 1)
          (((CNFEncoding.literal l).map bitToSymbol).reverse ++ left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := run l unread selector old word spare left right
  have hs := SourceLiteral.skip_run l
    (unread.map bitToSymbol ++ .mark :: registers selector l.index
      (word ++ GuardWriter.clause selector l.index l.positive) (spare + old + 1) right) left
  have hu : steps SourceLiteral.skip ⟨.running SourceLiteral.skip.start,
      cursor (CNFEncoding.literal l ++ unread) selector l.index
        (word ++ GuardWriter.clause selector l.index l.positive) (spare + old + 1) left right⟩ (l.index + 3) =
      ⟨.halted .accept, cursor unread selector l.index
        (word ++ GuardWriter.clause selector l.index l.positive) (spare + old + 1)
        (((CNFEncoding.literal l).map bitToSymbol).reverse ++ left) right⟩ := by
    simpa only [cursor, List.map_append, List.append_assoc] using hs
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs machine SourceLiteral.skip _ _ _ a (l.index + 3) .accept ht hu
  exact ⟨k, by simp only [stepRuntime]; omega, hr⟩

def polynomial : Polynomial := [183, 92, 14]
def stepPolynomial : Polynomial := [186, 93, 14]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 14 * n * n + 92 * n + 183 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
theorem stepPolynomial_eval (n : Nat) : stepPolynomial.eval n = 14 * n * n + 93 * n + 186 := by
  simp [stepPolynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (index remaining selector old written n : Nat)
    (h : index + remaining + selector + old + written ≤ n) : runtime index remaining selector old written ≤ polynomial.eval n := by
  have hl := SourceSpanLoad.runtime_le index remaining selector old written n h
  have hg := GuardWriter.runtime_le selector index written n (by omega)
  rw [SourceSpanLoad.polynomial_eval] at hl
  rw [GuardWriter.polynomial_eval] at hg
  rw [runtime, polynomial_eval]
  simp only [Nat.mul_assoc] at hl hg ⊢
  omega

theorem stepRuntime_le (index remaining selector old written n : Nat)
    (h : index + remaining + selector + old + written ≤ n) : stepRuntime index remaining selector old written ≤ stepPolynomial.eval n := by
  have hr := runtime_le index remaining selector old written n h
  rw [polynomial_eval] at hr
  rw [stepRuntime, stepPolynomial_eval]
  omega

theorem cursor_blank_tail (source : BitString) (selector old : Nat) (word : BitString)
    (capacity : Nat) (left : List Symbol) :
    TapeEquiv (cursor source selector old word capacity left []) (cursor source selector old word 0 left []) := by
  cases source with
  | nil =>
      refine ⟨rfl, ListEquiv.refl _, ?_⟩
      have ht := trailing_blanks_equiv (List.replicate selector .one ++ .mark ::
        (List.replicate old .one ++ .mark :: word.map bitToSymbol)) capacity
      simpa [cursor, registers, RemoteAdd.suffix, fromRight, List.append_assoc] using ht
  | cons b source =>
      refine ⟨rfl, ListEquiv.refl _, ?_⟩
      have ht := trailing_blanks_equiv (source.map bitToSymbol ++ .mark ::
        (List.replicate selector .one ++ .mark :: (List.replicate old .one ++ .mark :: word.map bitToSymbol))) capacity
      simpa [cursor, registers, RemoteAdd.suffix, fromRight, List.append_assoc] using ht

end PNP.Intuitionistic.SATArithmetic.StreamGuard
