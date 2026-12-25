import PNP.Intuitionistic.BlockMachine
import PNP.Intuitionistic.TapeRoutines

/-! A fixed three-symbol loader expands raw binary input into the block
alphabet used by BlockMachine. Its cursor is a temporary blank; a symbol-2
left sentinel is removed before the accepting exit. -/
namespace PNP.Intuitionistic.SATArithmetic.BlockInput

set_option maxHeartbeats 2000000

def raw (b : Bool) : Fin 3 := if b then 2 else 1
def lo (b : Bool) : Fin 3 := if b then 0 else 1
def hi (b : Bool) : Fin 3 := if b then 1 else 0

def carry (b : Bool) (c : Fin 3) : Fin 16 :=
  ⟨3 + 3 * b.toNat + c.val, by have := c.isLt; cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩
def turn (b : Bool) : Fin 16 := if b then 10 else 9
def back (b : Bool) : Fin 16 := if b then 12 else 11

def carryAction (b : Bool) (c s : Fin 3) : Instruction 16 :=
  if s = 0 then ⟨running3 (turn b), c, 1⟩ else ⟨running3 (carry b s), c, 1⟩

def backAction (b : Bool) (s : Fin 3) : Instruction 16 :=
  if s = 0 then
    if b then ⟨running3 14, 0, 1⟩ else ⟨running3 13, 0, 0⟩
  else ⟨running3 (back b), s, 0⟩

def action (q : Fin 16) (s : Fin 3) : Instruction 16 :=
  match q.val with
  | 0 => ⟨running3 1, s, 0⟩
  | 1 => ⟨running3 2, 2, 1⟩
  | 2 => if s = 0 then ⟨running3 15, 0, 0⟩
      else if s = 1 then ⟨running3 (carry false 0), 0, 1⟩
      else ⟨running3 (carry true 1), 0, 1⟩
  | 3 => carryAction false 0 s
  | 4 => carryAction false 1 s
  | 5 => carryAction false 2 s
  | 6 => carryAction true 0 s
  | 7 => carryAction true 1 s
  | 8 => carryAction true 2 s
  | 9 => ⟨running3 (back false), s, 0⟩
  | 10 => ⟨running3 (back true), s, 0⟩
  | 11 => backAction false s
  | 12 => backAction true s
  | 13 => ⟨running3 14, 1, 1⟩
  | 14 => ⟨running3 2, s, 1⟩
  | _ => if s = 2 then ⟨1, 0, 1⟩ else ⟨running3 15, s, 0⟩

def program : Program 16 := Program.ofFunction 0 action

theorem instruction_carry (b : Bool) (c s : Fin 3) :
    program.instruction (carry b c) s = carryAction b c s := by
  rw [program, Program.ofFunction_instruction]
  obtain ⟨c, hc⟩ := c
  have he : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases he with rfl | rfl | rfl <;> cases b <;> rfl

theorem instruction_back (b : Bool) (s : Fin 3) :
    program.instruction (back b) s = backAction b s := by
  rw [program, Program.ofFunction_instruction]
  cases b <;> rfl

theorem shift (b : Bool) (c : Fin 3) (word : List Bool) (L : List (Fin 3)) :
    program.runFrom ⟨running3 (carry b c), Tape3.fromRight L (word.map raw ++ [0])⟩
      (word.length + 1) =
    ⟨running3 (turn b), Tape3.fromRight ((word.map raw).reverse ++ c :: L) []⟩ := by
  induction word generalizing c L with
  | nil =>
      change program.step ⟨running3 (carry b c), Tape3.fromRight L [0]⟩ = _
      exact program.step_right _ 0 c _ L [] (by rw [instruction_carry]; simp [carryAction])
  | cons a word ih =>
      have hs : program.runFrom
          ⟨running3 (carry b c), Tape3.fromRight L (raw a :: (word.map raw ++ [0]))⟩ 1 =
          ⟨running3 (carry b (raw a)), Tape3.fromRight (c :: L) (word.map raw ++ [0])⟩ :=
        program.step_right _ _ _ _ _ _ (by
          rw [instruction_carry]; cases a <;> simp [carryAction, raw])
      have he := Program.chain hs (ih (raw a) (c :: L))
      simpa [List.map_cons, List.reverse_cons, List.append_assoc, Nat.add_comm] using he

theorem turn_back (b : Bool) (L : List (Fin 3)) :
    program.runFrom ⟨running3 (turn b), Tape3.fromRight L []⟩ 1 =
      ⟨running3 (back b), Tape3.fromLeft L [0]⟩ := by
  cases b <;> simp [Program.runFrom, program, Program.ofFunction_step, turn, back,
    action, Tape3.fromRight, Tape3.fromLeft, Tape3.act]

theorem finish (b : Bool) (L R : List (Fin 3)) :
    program.runFrom ⟨running3 (back b), Tape3.fromLeft (hi b :: 0 :: L) R⟩ 3 =
      ⟨running3 2, Tape3.fromRight (hi b :: lo b :: L) R⟩ := by
  cases b <;> simp [Program.runFrom, program, Program.ofFunction_step, back,
    action, backAction, lo, hi, Tape3.fromRight, Tape3.fromLeft, Tape3.act]

theorem convert_one (b : Bool) (word : List Bool) (L : List (Fin 3)) :
    program.runFrom ⟨running3 2, Tape3.fromRight L (raw b :: (word.map raw ++ [0]))⟩
      (2 * word.length + 6) =
      ⟨running3 2, Tape3.fromRight (hi b :: lo b :: L) (word.map raw ++ [0])⟩ := by
  have hs : program.runFrom
      ⟨running3 2, Tape3.fromRight L (raw b :: (word.map raw ++ [0]))⟩ 1 =
      ⟨running3 (carry b (hi b)), Tape3.fromRight (0 :: L) (word.map raw ++ [0])⟩ :=
    program.step_right _ _ _ _ _ _ (by cases b <;> rfl)
  have hshift := shift b (hi b) word (0 :: L)
  have hturn := turn_back b ((word.map raw).reverse ++ hi b :: 0 :: L)
  have hback := program.scan_left (back b) id (word.map raw).reverse (hi b :: 0 :: L) [0] (by
    intro s hs
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    rw [instruction_back]
    cases a <;> simp [backAction, raw])
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at hback
  have he := Program.chain (Program.chain (Program.chain (Program.chain hs hshift) hturn) hback)
    (finish b L (word.map raw ++ [0]))
  have htime : 1 + (word.length + 1) + 1 + word.length + 3 = 2 * word.length + 6 := by omega
  rwa [htime] at he

def blocks : List Bool → List (Fin 3)
  | [] => []
  | b :: rest => lo b :: hi b :: blocks rest

theorem blocks_length (word : List Bool) : (blocks word).length = 2 * word.length := by
  induction word with
  | nil => rfl
  | cons b word ih => simp [blocks, ih]; omega

theorem blocks_symbols (word : List Bool) :
    blocks word = BlockMachine.rightBlocks (word.map PNP.TM.bitToSymbol) := by
  induction word with
  | nil => rfl
  | cons b word ih => cases b <;> simp [blocks, BlockMachine.rightBlocks, ih, lo, hi,
      BlockMachine.low, BlockMachine.high, BlockMachine.symbolCode, PNP.TM.bitToSymbol]

theorem convert_all (word : List Bool) (L : List (Fin 3)) :
    program.runFrom ⟨running3 2, Tape3.fromRight L (word.map raw ++ [0])⟩
      (word.length * (word.length + 5)) =
      ⟨running3 2, Tape3.fromRight ((blocks word).reverse ++ L) [0]⟩ := by
  induction word generalizing L with
  | nil => rfl
  | cons b word ih =>
      have he := Program.chain (convert_one b word L) (ih (hi b :: lo b :: L))
      have htime : 2 * word.length + 6 + word.length * (word.length + 5) =
          (word.length + 1) * (word.length + 1 + 5) := by
        simp [Nat.add_mul, Nat.mul_add]; omega
      rw [htime] at he
      simpa [blocks, List.reverse_cons, List.append_assoc] using he

theorem blocks_binary (word : List Bool) (s : Fin 3) (hs : s ∈ blocks word) : s ≠ 2 := by
  induction word with
  | nil => simp [blocks] at hs
  | cons b word ih =>
      simp only [blocks, List.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      · cases b <;> decide
      · cases b <;> decide
      · exact ih hs

theorem start (word : List Bool) :
    program.runFrom ⟨running3 0, Tape3.fromRight [] (word.map raw ++ [0])⟩ 2 =
      ⟨running3 2, Tape3.fromRight [2] (word.map raw ++ [0])⟩ := by
  cases word with
  | nil =>
      simp [Program.runFrom, program, Program.ofFunction_step, action,
        Tape3.fromRight, Tape3.act]
  | cons b word =>
      simp [Program.runFrom, program, Program.ofFunction_step, action,
        Tape3.fromRight, Tape3.act]

theorem finish_all (word : List Bool) :
    program.runFrom ⟨running3 2, Tape3.fromRight ((blocks word).reverse ++ [2]) [0]⟩
      (2 * word.length + 2) = ⟨1, Tape3.fromRight [0] (blocks word ++ [0])⟩ := by
  have hs : program.runFrom
      ⟨running3 2, Tape3.fromRight ((blocks word).reverse ++ [2]) [0]⟩ 1 =
      ⟨running3 15, Tape3.fromLeft ((blocks word).reverse ++ [2]) [0]⟩ :=
    program.step_left 2 0 0 (running3 15) _ [] (by rfl)
  have hscan := program.scan_left 15 id (blocks word).reverse [2] [0] (by
    intro s hs
    have hn := blocks_binary word s (List.mem_reverse.mp hs)
    rw [program, Program.ofFunction_instruction]
    simp [action, hn])
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, blocks_length] at hscan
  have hend : program.runFrom ⟨running3 15, Tape3.fromLeft [2] (blocks word ++ [0])⟩ 1 =
      ⟨1, Tape3.fromRight [0] (blocks word ++ [0])⟩ := by
    simp [Program.runFrom, program, Program.ofFunction_step, action,
      Tape3.fromLeft, Tape3.fromRight, Tape3.act]
  have he := Program.chain (Program.chain hs hscan) hend
  have htime : 1 + 2 * word.length + 1 = 2 * word.length + 2 := by omega
  rwa [htime] at he

theorem load_exact (word : List Bool) :
    program.runFrom ⟨running3 0, Tape3.fromRight [] (word.map raw ++ [0])⟩
      (word.length * (word.length + 7) + 4) =
      ⟨1, Tape3.fromRight [0] (blocks word ++ [0])⟩ := by
  have h := Program.chain (Program.chain (start word) (convert_all word [2])) (finish_all word)
  have htime : 2 + word.length * (word.length + 5) + (2 * word.length + 2) =
      word.length * (word.length + 7) + 4 := by simp [Nat.mul_add]; omega
  rwa [htime] at h

def inputWord (x : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => (x / 2 ^ n % 2 == 1) :: inputWord x n

theorem inputWord_length (x n : Nat) : (inputWord x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [inputWord, ih]

theorem inputWord_symbols (x n : Nat) : (inputWord x n).map raw = inputSymbols x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hb : x / 2 ^ n % 2 = 0 ∨ x / 2 ^ n % 2 = 1 := by omega
      simp only [inputWord, inputSymbols, List.map_cons, ih]
      congr 1
      apply Fin.ext
      rcases hb with hb | hb <;> simp [raw, hb]

/-- The loader's proved quadratic time counts actual tape transitions. -/
def loadTime (n : Nat) : Nat := n * (n + 7) + 4

theorem load_code (x : Nat) :
    (program.run x (loadTime (bitLength x - 1))).code =
      configCode 1 0 (stackCode (blocks (inputWord x (bitLength x - 1)))) := by
  let word := inputWord x (bitLength x - 1)
  have hinit : (program.initial x).code =
      (Config3.mk (running3 (0 : Fin 16)) (Tape3.fromRight [] (word.map raw ++ [0]))).code := by
    simp only [Program.initial, program, Program.ofFunction, Config3.code,
      Tape3.ofList_rightCode, Tape3.fromRight_rightCode, stackCode_append_zero]
    rw [inputWord_symbols]
    rfl
  have h := program.runFrom_code_congr hinit (loadTime (bitLength x - 1))
  have hr := load_exact word
  have ht : word.length * (word.length + 7) + 4 = loadTime (bitLength x - 1) := by
    simp [word, inputWord_length, loadTime]
  rw [ht] at hr
  rw [hr] at h
  have hout : (Config3.mk (1 : Fin 18) (Tape3.fromRight [0] (blocks word ++ [0]))).code =
      configCode 1 0 (stackCode (blocks word)) := by
    change configCode 1 0 (Tape3.fromRight [0] (blocks word ++ [0])).rightCode = _
    rw [Tape3.fromRight_rightCode, stackCode_append_zero]
  exact h.trans hout

end PNP.Intuitionistic.SATArithmetic.BlockInput
