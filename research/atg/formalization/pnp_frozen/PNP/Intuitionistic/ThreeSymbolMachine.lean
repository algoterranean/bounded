import PNP.Intuitionistic.MachineAssembly

/-! A finite-control, three-symbol tape machine and its cost-preserving
compilation to the actual arithmetic machine encoding. One source step
is exactly one encoded transition, including writes and movement on halt. -/
namespace PNP.Intuitionistic.SATArithmetic

def stackCode : List (Fin 3) → Nat
  | [] => 0
  | s :: rest => s.val + 4 * stackCode rest

theorem stackCode_mod (xs : List (Fin 3)) : stackCode xs % 4 = (xs.headD 0).val := by
  cases xs with
  | nil => rfl
  | cons s xs =>
      have hs : s.val < 4 := by have := s.isLt; omega
      simp only [stackCode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs, List.headD_cons]

theorem stackCode_div (xs : List (Fin 3)) : stackCode xs / 4 = stackCode xs.tail := by
  cases xs with
  | nil => rfl
  | cons s xs =>
      have hs : s.val < 4 := by have := s.isLt; omega
      simp only [stackCode, Nat.add_mul_div_left _ _ (by decide : 0 < 4),
        Nat.div_eq_of_lt hs, Nat.zero_add, List.tail_cons]

structure Tape3 where
  left : List (Fin 3)
  head : Fin 3
  right : List (Fin 3)
  deriving DecidableEq, Repr

def Tape3.leftCode (t : Tape3) : Nat := stackCode t.left
def Tape3.rightCode (t : Tape3) : Nat := stackCode (t.head :: t.right)

def Tape3.act (t : Tape3) (write direction : Fin 3) : Tape3 :=
  match direction.val with
  | 0 => ⟨t.left.tail, t.left.headD 0, write :: t.right⟩
  | 1 => ⟨write :: t.left, t.right.headD 0, t.right.tail⟩
  | _ => ⟨t.left, write, t.right⟩

theorem Tape3.rightCode_mod (t : Tape3) : t.rightCode % 4 = t.head.val := stackCode_mod _
theorem Tape3.rightCode_div (t : Tape3) : t.rightCode / 4 = stackCode t.right := stackCode_div _

theorem Tape3.action_graph (t : Tape3) (w d : Fin 3) :
    TapeMove t.leftCode (t.rightCode / 4) w.val d.val (t.act w d).leftCode (t.act w d).rightCode := by
  have hd : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by have := d.isLt; omega
  have hhead : (t.left.headD 0).val ≤ 2 := by have := (t.left.headD 0).isLt; omega
  rw [Tape3.rightCode_div]
  rcases hd with hd | hd | hd
  · apply Or.inl
    simp only [Tape3.act, hd, Tape3.leftCode, Tape3.rightCode, stackCode_mod, stackCode_div, stackCode]
    exact ⟨trivial, hhead, trivial, by omega⟩
  · apply Or.inr ∘ Or.inl
    have hr := Nat.div_add_mod (stackCode t.right) 4
    rw [stackCode_mod, stackCode_div] at hr
    simp only [Tape3.act, hd, Tape3.leftCode, Tape3.rightCode, stackCode]
    exact ⟨trivial, by omega, by omega⟩
  · apply Or.inr ∘ Or.inr
    simp only [Tape3.act, hd, Tape3.leftCode, Tape3.rightCode, stackCode]
    exact ⟨trivial, trivial, by omega⟩

structure Config3 (n : Nat) where
  state : Fin (n + 2)
  tape : Tape3
  deriving DecidableEq, Repr

def Config3.code {n : Nat} (c : Config3 n) : Nat :=
  configCode c.state.val c.tape.leftCode c.tape.rightCode

def Program.step {n : Nat} (p : Program n) (c : Config3 n) : Config3 n :=
  if h : c.state.val < 2 then c else
    let i : Fin (3 * n) := ⟨3 * (c.state.val - 2) + c.tape.head.val, by
      have := c.state.isLt; have := c.tape.head.isLt; omega⟩
    let a := p.transition i
    ⟨a.next, c.tape.act a.write a.direction⟩

def Program.ofFunction {n : Nat} (start : Fin n)
    (action : Fin n → Fin 3 → Instruction n) : Program n :=
  ⟨start, fun i => action ⟨i.val / 3, by have := i.isLt; omega⟩
    ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩⟩

def running3 {n : Nat} (q : Fin n) : Fin (n + 2) := ⟨q.val + 2, by have := q.isLt; omega⟩

theorem Program.ofFunction_step {n : Nat} (start q : Fin n)
    (action : Fin n → Fin 3 → Instruction n) (t : Tape3) :
    (Program.ofFunction start action).step ⟨running3 q, t⟩ =
      ⟨(action q t.head).next, t.act (action q t.head).write (action q t.head).direction⟩ := by
  have hh := t.head.isLt
  have hdiv : (3 * q.val + t.head.val) / 3 = q.val := by omega
  have hmod : (3 * q.val + t.head.val) % 3 = t.head.val := by omega
  simp only [Program.step, running3, show ¬ q.val + 2 < 2 by omega, ↓reduceDIte,
    Nat.add_sub_cancel, Program.ofFunction]
  have hq : (⟨(3 * q.val + t.head.val) / 3, by omega⟩ : Fin n) = q := Fin.ext hdiv
  have hs : (⟨(3 * q.val + t.head.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = t.head := Fin.ext hmod
  simp only [hq, hs]

theorem Program.step_compiles {n : Nat} (p : Program n) (c : Config3 n) :
    MachineStep p.code c.code (p.step c).code := by
  refine Or.inr ⟨p.valid, n, p.start.val + 2, p.table, c.state.val,
    c.tape.leftCode, c.tape.rightCode, (p.step c).state.val,
    (p.step c).tape.leftCode, (p.step c).tape.rightCode, p.header, rfl, rfl, ?_⟩
  by_cases hh : c.state.val < 2
  · exact Or.inl ⟨by omega, by simp [Program.step, hh]⟩
  · apply Or.inr
    have hq := c.state.isLt
    have hr := c.tape.head.isLt
    let i : Fin (3 * n) := ⟨3 * (c.state.val - 2) + c.tape.head.val, by omega⟩
    let a := p.transition i
    have hs : p.step c = ⟨a.next, c.tape.act a.write a.direction⟩ := by
      simp only [Program.step, dif_neg hh]
      rfl
    rw [hs]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [Tape3.rightCode_mod]; omega
    · rw [Tape3.rightCode_mod, p.table_field i]
      have hw := a.write.isLt
      have hd := a.direction.isLt
      exact ⟨a.write.val, by omega, a.direction.val, by omega, rfl,
        c.tape.action_graph a.write a.direction⟩

def inputSymbols (x : Nat) : Nat → List (Fin 3)
  | 0 => []
  | n + 1 => ⟨x / 2 ^ n % 2 + 1, by have := Nat.mod_lt (x / 2 ^ n) (by decide : 0 < 2); omega⟩ ::
      inputSymbols x n

theorem inputSymbols_code (x n : Nat) : stackCode (inputSymbols x n) = inputTape x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [inputSymbols, stackCode, inputTape, ih]

def Tape3.ofList (xs : List (Fin 3)) : Tape3 := ⟨[], xs.headD 0, xs.tail⟩

theorem Tape3.ofList_rightCode (xs : List (Fin 3)) : (Tape3.ofList xs).rightCode = stackCode xs := by
  cases xs <;> rfl

def Program.initial {n : Nat} (p : Program n) (x : Nat) : Config3 n :=
  ⟨⟨p.start.val + 2, by have := p.start.isLt; omega⟩,
    Tape3.ofList (inputSymbols x (bitLength x - 1))⟩

theorem Program.initial_compiles {n : Nat} (p : Program n) (x : Nat) (hx : 1 ≤ x) :
    Initial p.code x (p.initial x).code := by
  refine ⟨hx, p.start.val + 2, Or.inl ⟨n, p.table, p.header, p.valid⟩, ?_⟩
  simp only [Program.initial, Config3.code, Tape3.ofList_rightCode, inputSymbols_code]
  rfl

def Program.runFrom {n : Nat} (p : Program n) (c : Config3 n) : Nat → Config3 n
  | 0 => c
  | t + 1 => p.step (p.runFrom c t)

theorem Program.runFrom_add {n : Nat} (p : Program n) (c : Config3 n) (i j : Nat) :
    p.runFrom c (i + j) = p.runFrom (p.runFrom c i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      change p.step (p.runFrom c (i + j)) = p.step (p.runFrom (p.runFrom c i) j)
      rw [ih]

theorem Program.step_code_congr {n : Nat} (p : Program n) {c d : Config3 n} (h : c.code = d.code) :
    (p.step c).code = (p.step d).code := by
  have hc := p.step_compiles c
  rw [h] at hc
  exact hc.deterministic (p.step_compiles d)

theorem Program.runFrom_code_congr {n : Nat} (p : Program n) {c d : Config3 n}
    (h : c.code = d.code) (t : Nat) : (p.runFrom c t).code = (p.runFrom d t).code := by
  induction t with
  | zero => exact h
  | succ t ih => exact p.step_code_congr ih

def Program.run {n : Nat} (p : Program n) (x t : Nat) : Config3 n := p.runFrom (p.initial x) t

theorem Program.execution_iff {n : Nat} (p : Program n) (x b time : Nat) (hx : 1 ≤ x) :
    Execution p.code x b time ↔ b ≤ 1 ∧ (p.run x time).state.val = b := by
  constructor
  · rintro ⟨trace, hi, ⟨hb, L, R, hh⟩, hs⟩
    have he (i : Nat) (hit : i ≤ time) : trace i = (p.run x i).code := by
      induction i with
      | zero => exact hi.unique (p.initial_compiles x hx)
      | succ i ih =>
          have hstep := hs i (by omega)
          rw [ih (by omega)] at hstep
          exact hstep.deterministic (p.step_compiles (p.run x i))
    have hc := (configCode_inj.mp (hh.symm.trans (he time (Nat.le_refl _)))).1
    exact ⟨hb, hc.symm⟩
  · rintro ⟨hb, hs⟩
    refine ⟨fun i => (p.run x i).code, p.initial_compiles x hx,
      ⟨hb, (p.run x time).tape.leftCode, (p.run x time).tape.rightCode, ?_⟩, ?_⟩
    · change configCode (p.run x time).state.val _ _ = _
      rw [hs]
    · intro i _
      exact p.step_compiles (p.run x i)

theorem Program.arithmetic_run_iff {n : Nat} (p : Program n) (x t b : Nat) (hx : 1 ≤ x) (ρ : NEnv) :
    (runWithin (.num p.code) (.num x) (.num t) (.num b)).truth ρ ↔
      ∃ time, time ≤ t ∧ b ≤ 1 ∧ (p.run x time).state.val = b := by
  simp only [runWithin_truth, ATerm.eval, p.execution_iff x b _ hx]

end PNP.Intuitionistic.SATArithmetic
