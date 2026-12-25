import PNP.Intuitionistic.ThreeSymbolMachine
import PNP.TM.Execution

/-! Two-cell blocks preserve all four symbols of the existing TM library.
Blank is 00, zero is 10, one is 01, and mark is 11 (low bit first).
Four physical steps implement a source write/move, also on halting steps.
The simulation starts on a block-encoded tape, not raw binary input. -/
namespace PNP.Intuitionistic.SATArithmetic.BlockMachine

open PNP.TM

def symbolCode : Symbol → Fin 4
  | .blank => 0
  | .zero => 1
  | .one => 2
  | .mark => 3

def symbolOfCode (s : Fin 4) : Symbol :=
  match s.val with
  | 0 => .blank
  | 1 => .zero
  | 2 => .one
  | _ => .mark

def low (s : Symbol) : Fin 3 := ⟨(symbolCode s).val % 2, by have := Nat.mod_lt (symbolCode s).val (by decide : 0 < 2); omega⟩
def high (s : Symbol) : Fin 3 := ⟨(symbolCode s).val / 2, by have := (symbolCode s).isLt; omega⟩

theorem symbolOfCode_code (s : Symbol) : symbolOfCode (symbolCode s) = s := by cases s <;> rfl
theorem symbol_digits (s : Symbol) : 2 * (high s).val + (low s).val = (symbolCode s).val :=
  Nat.div_add_mod _ 2

def sourceState {n : Nat} : MachineState n → Fin (n + 2)
  | .halted .reject => 0
  | .halted .accept => 1
  | .running q => running3 q

def direction : Direction → Fin 3
  | .left => 0
  | .right => 1
  | .stay => 2

def size (n : Nat) : Nat := 10 * n + 6

def liftState {n : Nat} (q : Fin (n + 2)) : Fin (size n + 2) :=
  ⟨q.val, by have := q.isLt; unfold size; omega⟩

def aState {n : Nat} (q : Fin n) : Fin (size n) :=
  ⟨q.val, by have := q.isLt; unfold size; omega⟩
def bState {n : Nat} (q : Fin n) (lo : Fin 2) : Fin (size n) :=
  ⟨n + 2 * q.val + lo.val, by have := q.isLt; have := lo.isLt; unfold size; omega⟩
def cState {n : Nat} (q : Fin n) (s : Symbol) : Fin (size n) :=
  ⟨3 * n + 4 * q.val + (symbolCode s).val, by
    have := q.isLt; have := (symbolCode s).isLt; unfold size; omega⟩
def dState {n : Nat} (q : Fin (n + 2)) (d : Fin 3) : Fin (size n) :=
  ⟨7 * n + 3 * q.val + d.val, by have := q.isLt; have := d.isLt; unfold size; omega⟩

def action {n : Nat} (M : TM n) (q : Fin (size n)) (s : Fin 3) : Instruction (size n) :=
  if ha : q.val < n then
    if hs : s.val < 2 then ⟨running3 (bState ⟨q.val, ha⟩ ⟨s.val, hs⟩), s, 1⟩
    else ⟨0, s, 2⟩
  else if hb : q.val < 3 * n then
    if hs : s.val < 2 then
      let old : Fin n := ⟨(q.val - n) / 2, by omega⟩
      let sym := symbolOfCode ⟨2 * s.val + (q.val - n) % 2, by
        have := Nat.mod_lt (q.val - n) (by decide : 0 < 2); omega⟩
      let tr := M.transition old sym
      ⟨running3 (cState old sym), high tr.write, 0⟩
    else ⟨0, s, 2⟩
  else if hc : q.val < 7 * n then
    let old : Fin n := ⟨(q.val - 3 * n) / 4, by omega⟩
    let sym := symbolOfCode ⟨(q.val - 3 * n) % 4, Nat.mod_lt _ (by decide)⟩
    let tr := M.transition old sym
    ⟨running3 (dState (sourceState tr.nextState) (direction tr.move)), low tr.write, direction tr.move⟩
  else
    let next : Fin (n + 2) := ⟨(q.val - 7 * n) / 3, by have := q.isLt; unfold size at this; omega⟩
    let dir : Fin 3 := ⟨(q.val - 7 * n) % 3, Nat.mod_lt _ (by decide)⟩
    ⟨liftState next, s, dir⟩

def program {n : Nat} (M : TM n) : Program (size n) :=
  Program.ofFunction (aState M.start) (action M)

theorem action_a {n : Nat} (M : TM n) (q : Fin n) (s : Symbol) :
    action M (aState q) (low s) = ⟨running3 (bState q ⟨(low s).val, by cases s <;> decide⟩), low s, 1⟩ := by
  have hq := q.isLt
  have hs : (low s).val < 2 := Nat.mod_lt _ (by decide)
  simp only [action, aState, dif_pos hq, dif_pos hs]

theorem action_b {n : Nat} (M : TM n) (q : Fin n) (s : Symbol) :
    action M (bState q ⟨(low s).val, by cases s <;> decide⟩) (high s) =
      ⟨running3 (cState q s), high (M.transition q s).write, 0⟩ := by
  have hq := q.isLt
  have hl : (low s).val < 2 := Nat.mod_lt _ (by decide)
  have hh : (high s).val < 2 := by cases s <;> decide
  have hnot : ¬ n + 2 * q.val + (low s).val < n := by omega
  have hyes : n + 2 * q.val + (low s).val < 3 * n := by omega
  simp only [action, bState, dif_neg hnot, dif_pos hyes, dif_pos hh]
  have hdiv : (n + 2 * q.val + (low s).val - n) / 2 = q.val := by omega
  have hmod : (n + 2 * q.val + (low s).val - n) % 2 = (low s).val := by omega
  have hfin : (⟨(n + 2 * q.val + (low s).val - n) / 2, by omega⟩ : Fin n) = q := Fin.ext hdiv
  have hsym : (⟨2 * (high s).val + (n + 2 * q.val + (low s).val - n) % 2, by omega⟩ : Fin 4) =
      symbolCode s := Fin.ext (by change 2 * (high s).val + _ = _; rw [hmod]; exact symbol_digits s)
  simp only [hfin, hsym, symbolOfCode_code]

theorem action_c {n : Nat} (M : TM n) (q : Fin n) (s : Symbol) (read : Fin 3) :
    action M (cState q s) read =
      ⟨running3 (dState (sourceState (M.transition q s).nextState) (direction (M.transition q s).move)),
        low (M.transition q s).write, direction (M.transition q s).move⟩ := by
  have hq := q.isLt
  have hs := (symbolCode s).isLt
  have ha : ¬ 3 * n + 4 * q.val + (symbolCode s).val < n := by omega
  have hb : ¬ 3 * n + 4 * q.val + (symbolCode s).val < 3 * n := by omega
  have hc : 3 * n + 4 * q.val + (symbolCode s).val < 7 * n := by omega
  simp only [action, cState, dif_neg ha, dif_neg hb, dif_pos hc]
  have hdiv : (3 * n + 4 * q.val + (symbolCode s).val - 3 * n) / 4 = q.val := by omega
  have hmod : (3 * n + 4 * q.val + (symbolCode s).val - 3 * n) % 4 = (symbolCode s).val := by omega
  have hfin : (⟨(3 * n + 4 * q.val + (symbolCode s).val - 3 * n) / 4, by omega⟩ : Fin n) = q := Fin.ext hdiv
  have hsym : (⟨(3 * n + 4 * q.val + (symbolCode s).val - 3 * n) % 4,
      Nat.mod_lt _ (by decide)⟩ : Fin 4) = symbolCode s := Fin.ext hmod
  simp only [hfin, hsym, symbolOfCode_code]

theorem action_d {n : Nat} (M : TM n) (q : Fin (n + 2)) (d read : Fin 3) :
    action M (dState q d) read = ⟨liftState q, read, d⟩ := by
  have hq := q.isLt
  have hd := d.isLt
  have ha : ¬ 7 * n + 3 * q.val + d.val < n := by omega
  have hb : ¬ 7 * n + 3 * q.val + d.val < 3 * n := by omega
  have hc : ¬ 7 * n + 3 * q.val + d.val < 7 * n := by omega
  simp only [action, dState, dif_neg ha, dif_neg hb, dif_neg hc]
  have hdiv : (7 * n + 3 * q.val + d.val - 7 * n) / 3 = q.val := by omega
  have hmod : (7 * n + 3 * q.val + d.val - 7 * n) % 3 = d.val := by omega
  have hfin : (⟨(7 * n + 3 * q.val + d.val - 7 * n) / 3, by omega⟩ : Fin (n + 2)) = q := Fin.ext hdiv
  have hdir : (⟨(7 * n + 3 * q.val + d.val - 7 * n) % 3,
      Nat.mod_lt _ (by decide)⟩ : Fin 3) = d := Fin.ext hmod
  simp only [hfin, hdir]

def rightBlocks : List Symbol → List (Fin 3)
  | [] => []
  | s :: rest => low s :: high s :: rightBlocks rest

def leftBlocks : List Symbol → List (Fin 3)
  | [] => []
  | s :: rest => high s :: low s :: leftBlocks rest

def tape (t : Tape) : Tape3 :=
  ⟨leftBlocks t.left, low t.head, high t.head :: rightBlocks t.right⟩

def config {n : Nat} (c : Config n) : Config3 (size n) :=
  ⟨liftState (sourceState c.state), tape c.tape⟩

private theorem tape_move (t : Tape) (w : Symbol) (d : Direction) :
    let written : Tape3 := ⟨leftBlocks t.left, low w, high w :: rightBlocks t.right⟩
    let moved := written.act (low w) (direction d)
    let movedTwice := moved.act moved.head (direction d)
    movedTwice.leftCode = (tape (applyMove (t.write w) d)).leftCode ∧
      movedTwice.rightCode = (tape (applyMove (t.write w) d)).rightCode := by
  obtain ⟨L, s, R⟩ := t
  cases d <;> cases L <;> cases R <;>
    simp [Tape3.act, direction, tape, leftBlocks, rightBlocks, Tape3.leftCode,
      Tape3.rightCode, stackCode, applyMove, Tape.write, Tape.moveLeft, Tape.moveRight,
      low, high, symbolCode]

theorem four_steps_running {n : Nat} (M : TM n) (q : Fin n) (t : Tape) :
    ((program M).runFrom (config ⟨.running q, t⟩) 4).code =
      (config (PNP.TM.step M ⟨.running q, t⟩)).code := by
  let tr := M.transition q t.head
  let b := bState q ⟨(low t.head).val, by cases t.head <;> decide⟩
  let c := cState q t.head
  let d := dState (sourceState tr.nextState) (direction tr.move)
  let t₁ : Tape3 := ⟨low t.head :: leftBlocks t.left, high t.head, rightBlocks t.right⟩
  let t₂ : Tape3 := ⟨leftBlocks t.left, low t.head, high tr.write :: rightBlocks t.right⟩
  let t₃ := t₂.act (low tr.write) (direction tr.move)
  have h₁ : (program M).step (config ⟨.running q, t⟩) = ⟨running3 b, t₁⟩ := by
    change (Program.ofFunction (aState M.start) (action M)).step ⟨running3 (aState q), tape t⟩ = _
    rw [Program.ofFunction_step]
    dsimp only [tape]
    change Config3.mk (action M (aState q) (low t.head)).next _ = _
    rw [action_a]
    rfl
  have h₂ : (program M).step ⟨running3 b, t₁⟩ = ⟨running3 c, t₂⟩ := by
    rw [program, Program.ofFunction_step]
    change Config3.mk (action M (bState q ⟨(low t.head).val, _⟩) (high t.head)).next _ = _
    rw [action_b]
    rfl
  have h₃ : (program M).step ⟨running3 c, t₂⟩ = ⟨running3 d, t₃⟩ := by
    rw [program, Program.ofFunction_step]
    change Config3.mk (action M (cState q t.head) (low t.head)).next _ = _
    rw [action_c]
  have h₄ : (program M).step ⟨running3 d, t₃⟩ =
      ⟨liftState (sourceState tr.nextState), t₃.act t₃.head (direction tr.move)⟩ := by
    rw [program, Program.ofFunction_step]
    change Config3.mk (action M (dState (sourceState tr.nextState) (direction tr.move)) t₃.head).next _ = _
    rw [action_d]
  change ((program M).step ((program M).step ((program M).step
    ((program M).step (config ⟨.running q, t⟩))))).code = _
  rw [h₁, h₂, h₃, h₄]
  have ht := tape_move t tr.write tr.move
  have hwrite : t₃ = (Tape3.mk (leftBlocks t.left) (low tr.write)
      (high tr.write :: rightBlocks t.right)).act (low tr.write) (direction tr.move) := by
    dsimp only [t₃, t₂]
    cases tr.move <;> rfl
  change configCode (liftState (sourceState tr.nextState)).val
    (t₃.act t₃.head (direction tr.move)).leftCode (t₃.act t₃.head (direction tr.move)).rightCode = _
  rw [hwrite, ht.1, ht.2]
  rfl

theorem four_steps {n : Nat} (M : TM n) (c : Config n) :
    ((program M).runFrom (config c) 4).code = (config (PNP.TM.step M c)).code := by
  obtain ⟨s, t⟩ := c
  cases s with
  | running q => exact four_steps_running M q t
  | halted h => cases h <;> rfl

theorem run_compiles {n : Nat} (M : TM n) (c : Config n) (steps : Nat) :
    ((program M).runFrom (config c) (4 * steps)).code =
      (config (PNP.TM.steps M c steps)).code := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [Nat.mul_succ, Program.runFrom_add]
      exact ((program M).runFrom_code_congr ih 4).trans (four_steps M (PNP.TM.steps M c steps))

end PNP.Intuitionistic.SATArithmetic.BlockMachine
