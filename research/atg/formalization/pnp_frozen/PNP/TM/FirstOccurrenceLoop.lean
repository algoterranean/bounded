import PNP.TM.SeenCounter
import PNP.TM.Subroutine

/-! Compare the prepared literal index with the right-side seen counter.
Repeated variables preserve seen; the next new index increments it. A
skipped index rejects. This loop exposes spent fields on failure; the
public wrapper performs unconditional restoration afterwards. -/
namespace PNP.TM.FirstOccurrenceLoop

open PNP.Strings

def left (length used remaining : Nat) (older : List Symbol) : List Symbol :=
  List.replicate length .one ++ .mark :: .mark :: OffsetCounter.requests used remaining older

def layout (assignment : BitString) (formula : List Symbol) (length ju jr su sr : Nat) (older : List Symbol) : Tape :=
  SeenCounter.layout assignment formula su sr (left length ju jr older)

theorem layout_offset (assignment : BitString) (formula : List Symbol) (length ju jr su sr : Nat) (older : List Symbol) :
    layout assignment formula length ju jr su sr older =
      OffsetCounter.layout ju jr 0 length older (SeenCounter.data assignment formula su sr) := by
  simp only [OffsetCounter.layout_eq, layout, SeenCounter.layout, left, OffsetCounter.requests,
    List.replicate_zero, List.nil_append]

def requestState (q : Fin 10) : Fin 36 := ⟨q.val, by omega⟩
def seenState (q : Fin 13) : Fin 36 := ⟨10 + q.val, by omega⟩
def finishState (q : Fin 13) : Fin 36 := ⟨23 + q.val, by omega⟩
def requestReturn : HaltState → MachineState 36
  | .accept => .running (seenState (SeenCounter.machine .consume).start)
  | .reject => .running (finishState (SeenCounter.machine .finish).start)
def seenReturn : HaltState → MachineState 36
  | .accept => .running (requestState OffsetCounter.machine.start)
  | .reject => .halted .reject

def machine : TM 36 where
  start := requestState OffsetCounter.machine.start
  transition := fun q s =>
    if h : q.val < 10 then
      let tr := OffsetCounter.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState requestState requestReturn tr.nextState, tr.write, tr.move⟩
    else if h' : q.val < 23 then
      let tr := (SeenCounter.machine .consume).transition ⟨q.val - 10, by omega⟩ s
      ⟨Subroutine.mapState seenState seenReturn tr.nextState, tr.write, tr.move⟩
    else
      let tr := (SeenCounter.machine .finish).transition ⟨q.val - 23, by omega⟩ s
      ⟨Subroutine.mapState finishState MachineState.halted tr.nextState, tr.write, tr.move⟩

theorem request_transition (q : Fin 10) (s : Symbol) : machine.transition (requestState q) s =
    ⟨Subroutine.mapState requestState requestReturn (OffsetCounter.machine.transition q s).nextState,
      (OffsetCounter.machine.transition q s).write, (OffsetCounter.machine.transition q s).move⟩ := by
  simp [machine, requestState, q.isLt]

theorem seen_transition (q : Fin 13) (s : Symbol) : machine.transition (seenState q) s =
    ⟨Subroutine.mapState seenState seenReturn ((SeenCounter.machine .consume).transition q s).nextState,
      ((SeenCounter.machine .consume).transition q s).write, ((SeenCounter.machine .consume).transition q s).move⟩ := by
  simp [machine, seenState, show ¬ 10 + q.val < 10 by omega, show 10 + q.val < 23 by omega]

theorem finish_transition (q : Fin 13) (s : Symbol) : machine.transition (finishState q) s =
    ⟨Subroutine.mapState finishState MachineState.halted ((SeenCounter.machine .finish).transition q s).nextState,
      ((SeenCounter.machine .finish).transition q s).write, ((SeenCounter.machine .finish).transition q s).move⟩ := by
  simp [machine, finishState, show ¬ 23 + q.val < 10 by omega, show ¬ 23 + q.val < 23 by omega]

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem one (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (length ju jr su sr : Nat) (older : List Symbol) :
    ∃ t, t ≤ 2 * (length + ju) + 2 * (assignment.length + formula.length + su) + 14 ∧
      steps machine ⟨.running machine.start, layout assignment formula length ju (jr + 1) su (sr + 1) older⟩ t =
        ⟨.running machine.start, layout assignment formula length (ju + 1) jr (su + 1) sr older⟩ := by
  obtain ⟨i, hi, hr⟩ := Subroutine.bounded_run OffsetCounter.machine machine requestState requestReturn request_transition
    _ _ _ .accept (OffsetCounter.consume ju jr 0 length older (SeenCounter.data assignment formula su (sr + 1)))
  obtain ⟨j, hj, hs⟩ := Subroutine.bounded_run (SeenCounter.machine .consume) machine seenState seenReturn seen_transition
    _ _ _ .accept (SeenCounter.consume assignment formula hf su sr (left length (ju + 1) jr older))
  have hr' : steps machine ⟨.running machine.start, layout assignment formula length ju (jr + 1) su (sr + 1) older⟩ i =
      ⟨requestReturn .accept, layout assignment formula length (ju + 1) jr su (sr + 1) older⟩ := by
    simpa only [layout_offset] using hr
  exact ⟨i + j, by omega, chain hr' hs⟩

def cost (length index seen width size : Nat) : Nat :=
  2 * (length + index) + 2 * (width + size + seen) + 16

theorem success (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (length ju jr su sr : Nat) (older : List Symbol) (h : jr ≤ sr) :
    ∃ t, t ≤ (jr + 1) * cost length (ju + jr) (su + sr) assignment.length formula.length ∧
      steps machine ⟨.running machine.start, layout assignment formula length ju jr su sr older⟩ t =
        ⟨.halted .accept, layout assignment formula length 0 (ju + jr) 0
          (su + sr + if jr = sr then 1 else 0) older⟩ := by
  induction jr generalizing ju su sr with
  | zero =>
      obtain ⟨i, hi, hr⟩ := Subroutine.bounded_run OffsetCounter.machine machine requestState requestReturn request_transition
        _ _ _ .reject (OffsetCounter.exhausted ju 0 length older (SeenCounter.data assignment formula su sr))
      obtain ⟨k, hk, hs⟩ := SeenCounter.finish_run assignment formula hf su sr (left length 0 ju older)
      obtain ⟨j, hj, ht⟩ := Subroutine.bounded_run (SeenCounter.machine .finish) machine finishState MachineState.halted
        finish_transition _ _ _ .accept hs
      have hr' : steps machine ⟨.running machine.start, layout assignment formula length ju 0 su sr older⟩ i =
          ⟨requestReturn .reject, layout assignment formula length 0 ju su sr older⟩ := by
        simpa only [layout_offset] using hr
      refine ⟨i + j, ?_, ?_⟩
      · simp only [Nat.add_zero, Nat.zero_add, Nat.one_mul, cost]; omega
      · simpa only [Nat.add_zero, eq_comm (a := 0)] using chain hr' ht
  | succ jr ih =>
      cases sr with
      | zero => omega
      | succ sr =>
          obtain ⟨i, hi, hr⟩ := one assignment formula hf length ju jr su sr older
          obtain ⟨j, hj, ht⟩ := ih (ju + 1) (su + 1) sr (by omega)
          have hcj : ju + 1 + jr = ju + (jr + 1) := by omega
          have hcs : su + 1 + sr = su + (sr + 1) := by omega
          rw [hcj, hcs] at hj ht
          refine ⟨i + j, ?_, ?_⟩
          · rw [Nat.add_mul, Nat.one_mul]
            unfold cost at *
            omega
          · simpa only [Nat.succ.injEq] using chain hr ht

theorem failure (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (length ju jr su sr : Nat) (older : List Symbol) (h : sr < jr) :
    ∃ t, t ≤ (sr + 1) * cost length (ju + jr) (su + sr) assignment.length formula.length ∧
      steps machine ⟨.running machine.start, layout assignment formula length ju jr su sr older⟩ t =
        ⟨.halted .reject, layout assignment formula length (ju + sr + 1) (jr - sr - 1) (su + sr) 0 older⟩ := by
  induction sr generalizing ju jr su with
  | zero =>
      cases jr with
      | zero => omega
      | succ jr =>
          obtain ⟨i, hi, hr⟩ := Subroutine.bounded_run OffsetCounter.machine machine requestState requestReturn request_transition
            _ _ _ .accept (OffsetCounter.consume ju jr 0 length older (SeenCounter.data assignment formula su 0))
          obtain ⟨j, hj, hs⟩ := Subroutine.bounded_run (SeenCounter.machine .consume) machine seenState seenReturn seen_transition
            _ _ _ .reject (SeenCounter.empty assignment formula hf su (left length (ju + 1) jr older))
          have hr' : steps machine ⟨.running machine.start, layout assignment formula length ju (jr + 1) su 0 older⟩ i =
              ⟨requestReturn .accept, layout assignment formula length (ju + 1) jr su 0 older⟩ := by
            simpa only [layout_offset] using hr
          refine ⟨i + j, ?_, ?_⟩
          · simp only [Nat.add_zero, Nat.zero_add, Nat.one_mul, cost]; omega
          · simpa only [Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel] using chain hr' hs
  | succ sr ih =>
      cases jr with
      | zero => omega
      | succ jr =>
          obtain ⟨i, hi, hr⟩ := one assignment formula hf length ju jr su sr older
          obtain ⟨j, hj, ht⟩ := ih (ju + 1) jr (su + 1) (by omega)
          rw [show ju + 1 + jr = ju + (jr + 1) by omega,
            show su + 1 + sr = su + (sr + 1) by omega] at hj
          refine ⟨i + j, ?_, ?_⟩
          · rw [Nat.add_mul, Nat.one_mul]
            unfold cost at *
            omega
          · simpa only [Nat.add_assoc, Nat.add_comm 1 sr, Nat.add_sub_add_right] using chain hr ht

end PNP.TM.FirstOccurrenceLoop
