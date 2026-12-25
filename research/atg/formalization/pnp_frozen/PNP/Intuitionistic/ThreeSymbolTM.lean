import PNP.Intuitionistic.MachineDecoding
import PNP.Intuitionistic.WordCode

/-! Embed an ordinary three-symbol program into the project's four-symbol
TM model with one transition per transition, including halting writes and
head movement. Raw binary input requires no preprocessing. -/
namespace PNP.Intuitionistic.SATArithmetic.ThreeSymbolTM

open PNP.TM PNP.Strings

def symbol (s : Fin 3) : Symbol :=
  match s.val with | 0 => .blank | 1 => .zero | _ => .one

def readSymbol : Symbol → Fin 3
  | .blank => 0 | .zero => 1 | .one => 2 | .mark => 0

def direction (d : Fin 3) : Direction :=
  match d.val with | 0 => .left | 1 => .right | _ => .stay

def state {n : Nat} (q : Fin (n + 2)) : MachineState n :=
  if h0 : q.val = 0 then .halted .reject else
    if h : q.val = 1 then .halted .accept else
      .running ⟨q.val - 2, by have := q.isLt; omega⟩

def tape (t : Tape3) : Tape := ⟨t.left.map symbol, symbol t.head, t.right.map symbol⟩
def config {n : Nat} (c : Config3 n) : Config n := ⟨state c.state, tape c.tape⟩

def transition {n : Nat} (p : Program n) (q : Fin n) (s : Symbol) : Transition n :=
  if s = .mark then ⟨.halted .reject, .mark, .stay⟩ else
    let a := p.transition ⟨3 * q.val + (readSymbol s).val, by have := q.isLt; have := (readSymbol s).isLt; omega⟩
    ⟨state a.next, symbol a.write, direction a.direction⟩

def machine {n : Nat} (p : Program n) : TM n := ⟨transition p, p.start⟩

theorem read_symbol (s : Fin 3) : readSymbol (symbol s) = s := by
  rcases s with ⟨s, hs⟩
  have he : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases he with rfl | rfl | rfl <;> rfl

theorem symbol_not_mark (s : Fin 3) : symbol s ≠ .mark := by
  rcases s with ⟨s, hs⟩
  have he : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases he with rfl | rfl | rfl <;> simp [symbol]

theorem state_running {n : Nat} (q : Fin n) : state (running3 q) = .running q := by
  simp only [state, running3, show q.val + 2 ≠ 0 by omega, show q.val + 2 ≠ 1 by omega,
    ↓reduceDIte, Nat.add_sub_cancel]

theorem state_halted {n : Nat} (q : Fin (n + 2)) (b : HaltState) :
    state q = .halted b ↔ q.val = TMCompilation.result b := by
  cases b <;> simp only [state, TMCompilation.result] <;> split <;> simp_all
  all_goals split <;> simp_all

theorem tape_act (t : Tape3) (w d : Fin 3) :
    tape (t.act w d) = applyMove ((tape t).write (symbol w)) (direction d) := by
  rcases d with ⟨d, hd⟩
  have he : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases t with ⟨L, h, R⟩
  rcases he with rfl | rfl | rfl
  · cases L <;> rfl
  · cases R <;> rfl
  · rfl

theorem step {n : Nat} (p : Program n) (c : Config3 n) :
    TM.step (machine p) (config c) = config (p.step c) := by
  by_cases hh : c.state.val < 2
  · have he : c.state.val = 0 ∨ c.state.val = 1 := by omega
    rcases he with he | he <;> simp [Program.step, config, state, he, TM.step]
  · let q : Fin n := ⟨c.state.val - 2, by have := c.state.isLt; omega⟩
    have he : c.state = running3 q := Fin.ext (by simp only [running3, q]; omega)
    have hs : state c.state = .running q := by rw [he, state_running]
    simp only [TM.step, config, hs, machine, transition,
      show (tape c.tape).read = symbol c.tape.head by rfl,
      symbol_not_mark, ↓reduceIte, read_symbol]
    simp only [Program.step, dif_neg hh]
    rw [tape_act]

theorem runFrom {n : Nat} (p : Program n) (c : Config3 n) (time : Nat) :
    steps (machine p) (config c) time = config (p.runFrom c time) := by
  induction time with
  | zero => rfl
  | succ time ih => rw [steps_succ, ih, step]; rfl

theorem symbol_raw (b : Bool) : symbol (BlockInput.raw b) = bitToSymbol b := by cases b <;> rfl

theorem initial {n : Nat} (p : Program n) (w : BitString) :
    config (p.initial (WordCode.code w)) = initConfig (machine p) w := by
  have hi : inputSymbols (WordCode.code w) (bitLength (WordCode.code w) - 1) = w.map BlockInput.raw := by
    rw [← BlockInput.inputWord_symbols, WordCode.length, Nat.add_sub_cancel, WordCode.inputWord_code]
  simp only [Program.initial, hi, config]
  have hs : state (⟨p.start.val + 2, by have := p.start.isLt; omega⟩ : Fin (n + 2)) = .running p.start :=
    state_running p.start
  rw [hs]
  cases w with
  | nil => rfl
  | cons b w =>
      simp only [List.map_cons, tape, Tape3.ofList, List.headD_cons, List.tail_cons, List.map_nil,
        List.map_map, show symbol ∘ BlockInput.raw = bitToSymbol by funext b; exact symbol_raw b,
        symbol_raw, initConfig, initTape, machine]

theorem execution_iff {n e : Nat} {p : Program n} (h : MachineDecoding.Represents p e)
    (w : BitString) (b : HaltState) (time : Nat) :
    Execution e (WordCode.code w) (TMCompilation.result b) time ↔
      (steps (machine p) (initConfig (machine p) w) time).state = .halted b := by
  rw [h.execution_iff _ _ _ (WordCode.positive w), ← initial p w, runFrom]
  change (_ ∧ (p.run (WordCode.code w) time).state.val = TMCompilation.result b) ↔
    state (p.run (WordCode.code w) time).state = .halted b
  rw [state_halted]
  have hb : TMCompilation.result b ≤ 1 := by cases b <;> decide
  simp only [hb, true_and]

end PNP.Intuitionistic.SATArithmetic.ThreeSymbolTM
