import PNP.Intuitionistic.TapeRoutines

/-! Bounded sequential composition of actual three-symbol programs.
An accepting exit transfers control; rejection remains terminal. -/
namespace PNP.Intuitionistic.SATArithmetic

theorem Program.step_halted {n : Nat} (p : Program n) (c : Config3 n) (h : c.state.val < 2) :
    p.step c = c := by simp only [Program.step, dif_pos h]

theorem Program.runFrom_halted {n : Nat} (p : Program n) (c : Config3 n) (h : c.state.val < 2) (t : Nat) :
    p.runFrom c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Program.runFrom, ih, p.step_halted c h]

theorem Program.runFrom_head {n : Nat} (p : Program n) (c : Config3 n) (t : Nat) :
    p.runFrom c (t + 1) = p.runFrom (p.step c) t := by
  rw [Nat.add_comm t 1, p.runFrom_add]
  rfl

theorem Program.first_halt {n : Nat} (p : Program n) (c : Config3 n) (budget : Nat)
    (h : (p.runFrom c budget).state.val < 2) :
    ∃ time, time ≤ budget ∧ p.runFrom c time = p.runFrom c budget ∧
      ∀ i, i < time → 2 ≤ (p.runFrom c i).state.val := by
  induction budget generalizing c with
  | zero => exact ⟨0, Nat.le_refl _, rfl, by intro i hi; omega⟩
  | succ budget ih =>
      by_cases hc : c.state.val < 2
      · exact ⟨0, by omega, (p.runFrom_halted c hc _).symm, by intro i hi; omega⟩
      · rw [p.runFrom_head] at h
        obtain ⟨time, ht, he, hr⟩ := ih (p.step c) h
        refine ⟨time + 1, by omega, ?_, ?_⟩
        · rw [p.runFrom_head, p.runFrom_head, he]
        · intro i hi
          cases i with
          | zero => exact Nat.le_of_not_gt hc
          | succ i => rw [p.runFrom_head]; exact hr i (by omega)

def Config3.mapState {n m : Nat} (f : Fin (n + 2) → Fin (m + 2)) (c : Config3 n) : Config3 m :=
  ⟨f c.state, c.tape⟩

theorem Program.simulate_prefix {n m : Nat} (p : Program n) (q : Program m)
    (f : Fin (n + 2) → Fin (m + 2))
    (hs : ∀ c, 2 ≤ c.state.val → q.step (c.mapState f) = (p.step c).mapState f)
    (c : Config3 n) (time : Nat) (hr : ∀ i, i < time → 2 ≤ (p.runFrom c i).state.val) :
    q.runFrom (c.mapState f) time = (p.runFrom c time).mapState f := by
  induction time with
  | zero => rfl
  | succ time ih =>
      rw [Program.runFrom, ih (by intro i hi; exact hr i (by omega)), hs _ (hr time (by omega))]
      rfl

namespace ProgramSeq

def left {n m : Nat} (q : Program m) (s : Fin (n + 2)) : Fin (n + m + 2) :=
  if s.val = 1 then ⟨n + q.start.val + 2, by have := q.start.isLt; omega⟩
  else ⟨s.val, by have := s.isLt; omega⟩

def right (n : Nat) {m : Nat} (s : Fin (m + 2)) : Fin (n + m + 2) :=
  if s.val < 2 then ⟨s.val, by omega⟩ else ⟨n + s.val, by have := s.isLt; omega⟩

def leftControl {n : Nat} (m : Nat) (s : Fin n) : Fin (n + m) := ⟨s.val, by have := s.isLt; omega⟩
def rightControl (n : Nat) {m : Nat} (s : Fin m) : Fin (n + m) := ⟨n + s.val, by have := s.isLt; omega⟩

def leftInstruction {n m : Nat} (q : Program m) (a : Instruction n) : Instruction (n + m) :=
  ⟨left q a.next, a.write, a.direction⟩
def rightInstruction (n : Nat) {m : Nat} (a : Instruction m) : Instruction (n + m) :=
  ⟨right n a.next, a.write, a.direction⟩

def action {n m : Nat} (p : Program n) (q : Program m) (s : Fin (n + m)) (read : Fin 3) : Instruction (n + m) :=
  if h : s.val < n then leftInstruction q (p.instruction ⟨s.val, h⟩ read)
  else rightInstruction n (q.instruction ⟨s.val - n, by have := s.isLt; omega⟩ read)

def program {n m : Nat} (p : Program n) (q : Program m) : Program (n + m) :=
  Program.ofFunction (leftControl m p.start) (action p q)

theorem action_left {n m : Nat} (p : Program n) (q : Program m) (s : Fin n) (read : Fin 3) :
    action p q (leftControl m s) read = leftInstruction q (p.instruction s read) := by
  simp only [action, leftControl, dif_pos s.isLt]

theorem action_right {n m : Nat} (p : Program n) (q : Program m) (s : Fin m) (read : Fin 3) :
    action p q (rightControl n s) read = rightInstruction n (q.instruction s read) := by
  have hn : ¬ n + s.val < n := by omega
  simp only [action, rightControl, dif_neg hn]
  have he : (⟨n + s.val - n, by omega⟩ : Fin m) = s := Fin.ext (by simp)
  rw [he]

theorem left_running {n m : Nat} (q : Program m) (s : Fin n) :
    left q (running3 s) = running3 (leftControl m s) := by
  simp [left, running3, leftControl]

theorem right_running {n m : Nat} (s : Fin m) :
    right n (running3 s) = running3 (rightControl n s) := by
  simp [right, running3, rightControl, Nat.add_assoc, show ¬ s.val + 2 < 2 by omega]

theorem step_left {n m : Nat} (p : Program n) (q : Program m) (c : Config3 n)
    (hc : 2 ≤ c.state.val) :
    (program p q).step (c.mapState (left q)) = (p.step c).mapState (left q) := by
  obtain ⟨s, t⟩ := c
  change 2 ≤ s.val at hc
  let old : Fin n := ⟨s.val - 2, by have := s.isLt; omega⟩
  have he : s = running3 old := Fin.ext (by simp only [running3, old]; omega)
  rw [he]
  simp only [Config3.mapState, left_running, program, Program.ofFunction_step, action_left,
    p.step_running, leftInstruction]

theorem step_right {n m : Nat} (p : Program n) (q : Program m) (c : Config3 m) :
    (program p q).step (c.mapState (right n)) = (q.step c).mapState (right n) := by
  by_cases hc : c.state.val < 2
  · have ht : (c.mapState (right n)).state.val < 2 := by simp [Config3.mapState, right, hc]
    rw [(program p q).step_halted _ ht, q.step_halted c hc]
  · obtain ⟨s, t⟩ := c
    change ¬ s.val < 2 at hc
    let old : Fin m := ⟨s.val - 2, by have := s.isLt; omega⟩
    have he : s = running3 old := Fin.ext (by simp only [running3, old]; omega)
    rw [he]
    simp only [Config3.mapState, right_running, program, Program.ofFunction_step, action_right,
      q.step_running, rightInstruction]

theorem run_right {n m : Nat} (p : Program n) (q : Program m) (c : Config3 m) (time : Nat) :
    (program p q).runFrom (c.mapState (right n)) time = (q.runFrom c time).mapState (right n) := by
  induction time with
  | zero => rfl
  | succ time ih => rw [Program.runFrom, ih, step_right]; rfl

/-- The first component may have halted before its supplied budget. The
composite uses the first exit time, so padding never overstates correctness. -/
theorem bounded_run {n m : Nat} (p : Program n) (q : Program m) (c : Config3 n)
    (middle : Tape3) (out : Config3 m) (i j : Nat)
    (hp : p.runFrom c i = ⟨1, middle⟩)
    (hq : q.runFrom ⟨running3 q.start, middle⟩ j = out) :
    ∃ time, time ≤ i + j ∧
      (program p q).runFrom (c.mapState (left q)) time = out.mapState (right n) := by
  have hh : (p.runFrom c i).state.val < 2 := by rw [hp]; simp
  obtain ⟨k, hk, he, hr⟩ := p.first_halt c i hh
  have hs := p.simulate_prefix (program p q) (left q) (step_left p q) c k hr
  rw [he, hp] at hs
  have hmid : (Config3.mk (1 : Fin (n + 2)) middle).mapState (left q) =
      (Config3.mk (running3 q.start) middle).mapState (right n) := by
    simp [Config3.mapState, left, right, running3, Nat.add_assoc,
      show ¬ q.start.val + 2 < 2 by omega]
  rw [hmid] at hs
  have hs' := run_right p q ⟨running3 q.start, middle⟩ j
  rw [hq] at hs'
  exact ⟨k + j, by omega, Program.chain hs hs'⟩

end ProgramSeq
end PNP.Intuitionistic.SATArithmetic
