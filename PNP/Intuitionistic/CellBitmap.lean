import PNP.Intuitionistic.BitLiteralStream
import PNP.TM.EncodingSoundness

/-! Actual generation of the four-bit one-hot fields for physical tape symbols.
The input stream preserves both its binary source and a unary output register.
Only the four fixed symbol glyphs are compiled into finite control. -/
namespace PNP.Intuitionistic.SATArithmetic.CellBitmap

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.Complexity

/-- Symbol order is zero, one, blank, mark, as in the tableau encoding. -/
def glyph : Symbol → BitString
  | .zero => [true, false, false, false]
  | .one => [false, true, false, false]
  | .blank => [false, false, true, false]
  | .mark => [false, false, false, true]

theorem glyph_length (s : Symbol) : (glyph s).length = 4 := by cases s <;> rfl

theorem glyph_encoding (s : Symbol) :
    glyph s = (List.range 4).map (fun j => decide (j = Encoding.encodeSymbol s)) := by
  cases s <;> rfl

def quad (a b c d : Bool) : TM 20 := seq (pair a b) (pair c d)

theorem quad_run (a b c d : Bool) (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 8 * base + 8 * word.length + 32 ∧
      steps (quad a b c d) ⟨.running (quad a b c d).start, layout base word (spare + 4) left right⟩ k =
        ⟨.halted .accept, layout base (word ++ [a, b, c, d]) spare left right⟩ := by
  obtain ⟨j, hj, ht⟩ := pair_run a b base word (spare + 2) left right
  obtain ⟨k, hk, hu⟩ := pair_run c d base (word ++ [a, b]) spare left right
  obtain ⟨t, htime, hr⟩ := seq_bounded_runs (pair a b) (pair c d) _ _ _ j k .accept ht hu
  refine ⟨t, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hk
    omega
  · simpa only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc] using hr

def writer : Symbol → TM 20
  | .zero => quad true false false false
  | .one => quad false true false false
  | .blank => quad false false true false
  | .mark => quad false false false true

theorem writer_run (s : Symbol) (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 8 * base + 8 * word.length + 32 ∧
      steps (writer s) ⟨.running (writer s).start, layout base word (spare + 4) left right⟩ k =
        ⟨.halted .accept, layout base (word ++ glyph s) spare left right⟩ := by
  cases s <;> exact quad_run _ _ _ _ base word spare left right

abbrev cursor := BitLiteralStream.cursor

def back (b : Bool) : TM 3 := BitLiteralStream.back b
def writeGlyph (b : Bool) : TM 23 := seq (writer (bitToSymbol b)) (back b)
def seek (b : Bool) : TM 25 := seq BinarySpan.inward (writeGlyph b)
def branch (b : Bool) : TM 26 := seq (BitLiteralStream.prepare b) (seek b)

theorem branch_run (b : Bool) (values : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k + 1 ≤ 8 * base + 8 * word.length + 2 * values.length + 39 ∧
      steps (branch b) ⟨.running (branch b).start, cursor (b :: values) base word (spare + 4) left right⟩ k =
        ⟨.halted .accept, cursor values base (word ++ glyph (bitToSymbol b)) spare (bitToSymbol b :: left) right⟩ := by
  let output := word ++ glyph (bitToSymbol b)
  have hrestore : steps (BitLiteralStream.restore b) ⟨.running (BitLiteralStream.restore b).start,
      BinarySpan.tape values (RemoteAdd.suffix base output spare right) left⟩ 1 =
      ⟨.halted .accept, cursor values base output spare (bitToSymbol b :: left) right⟩ := by
    cases values <;> rfl
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs BinarySpan.outward (BitLiteralStream.restore b) _ _ _ (values.length + 2) 1 .accept
    (BinarySpan.outward_run values (RemoteAdd.suffix base output spare right) left) hrestore
  obtain ⟨btime, hb, hu⟩ := writer_run (bitToSymbol b) base word spare (BinarySpan.frame values left) right
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs (writer (bitToSymbol b)) (back b) _ _ _ btime a .accept hu ht
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs BinarySpan.inward (writeGlyph b) _ _ _ (values.length + 2) c .accept
    (BinarySpan.inward_run values (RemoteAdd.suffix base word (spare + 4) right) left) hv
  have hprepare : steps (BitLiteralStream.prepare b) ⟨.running (BitLiteralStream.prepare b).start,
      cursor (b :: values) base word (spare + 4) left right⟩ 1 =
      ⟨.halted .accept, BinarySpan.tape values (RemoteAdd.suffix base word (spare + 4) right) left⟩ := by
    cases b <;> rfl
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (BitLiteralStream.prepare b) (seek b) _ _ _ 1 d .accept hprepare hw
  exact ⟨k, by omega, hr⟩

def embed (b : Bool) (q : Fin 26) : Fin 53 :=
  if b then ⟨26 + q.val, by omega⟩ else ⟨q.val, by omega⟩
def resume : HaltState → MachineState 53
  | .accept => .running 52
  | .reject => .halted .reject
def machine : TM 53 where
  start := 52
  transition := fun q s =>
    if h : q.val < 26 then
      let tr := (branch false).transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState (embed false) resume tr.nextState, tr.write, tr.move⟩
    else if h' : q.val < 52 then
      let tr := (branch true).transition ⟨q.val - 26, by omega⟩ s
      ⟨Subroutine.mapState (embed true) resume tr.nextState, tr.write, tr.move⟩
    else match s with
      | .zero => ⟨.running (embed false (branch false).start), .zero, .stay⟩
      | .one => ⟨.running (embed true (branch true).start), .one, .stay⟩
      | .mark => ⟨.halted .accept, .mark, .stay⟩
      | _ => ⟨.halted .reject, s, .stay⟩

theorem embedded_transition (b : Bool) (q : Fin 26) (s : Symbol) :
    machine.transition (embed b q) s =
      ⟨Subroutine.mapState (embed b) resume ((branch b).transition q s).nextState,
        ((branch b).transition q s).write, ((branch b).transition q s).move⟩ := by
  cases b
  · simp [machine, embed, q.isLt]
  · simp [machine, embed, show ¬ 26 + q.val < 26 by omega, show 26 + q.val < 52 by omega]

theorem step_run (b : Bool) (values : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 8 * base + 8 * word.length + 2 * values.length + 39 ∧
      steps machine ⟨.running machine.start, cursor (b :: values) base word (spare + 4) left right⟩ k =
        ⟨.running machine.start, cursor values base (word ++ glyph (bitToSymbol b)) spare (bitToSymbol b :: left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := branch_run b values base word spare left right
  obtain ⟨t, hb, hu⟩ := Subroutine.bounded_run (branch b) machine (embed b) resume (embedded_transition b) _ _ _ .accept ht
  have hs : steps machine ⟨.running machine.start, cursor (b :: values) base word (spare + 4) left right⟩ 1 =
      ⟨.running (embed b (branch b).start), cursor (b :: values) base word (spare + 4) left right⟩ := by
    cases b <;> rfl
  exact ⟨1 + t, by omega, chain hs hu⟩

def bits (values : BitString) : BitString := values.flatMap (fun b => glyph (bitToSymbol b))
def runtime (base count written : Nat) : Nat := count * (8 * base + 8 * written + 34 * count + 39) + 1

theorem bits_cons (b : Bool) (values : BitString) : bits (b :: values) = glyph (bitToSymbol b) ++ bits values := rfl

theorem bits_length (values : BitString) : (bits values).length = 4 * values.length := by
  induction values with
  | nil => rfl
  | cons b values ih => simp only [bits_cons, List.length_append, glyph_length, ih, List.length_cons]; omega

theorem run_uniform (values : BitString) (base : Nat) (word : BitString) (spare limit : Nat) (left right : List Symbol)
    (hlimit : word.length + (bits values).length ≤ limit) :
    ∃ k, k ≤ values.length * (8 * base + 8 * limit + 2 * values.length + 39) + 1 ∧
      steps machine ⟨.running machine.start, cursor values base word ((bits values).length + spare) left right⟩ k =
        ⟨.halted .accept, layout base (word ++ bits values) spare ((values.map bitToSymbol).reverse ++ left) right⟩ := by
  induction values generalizing word left with
  | nil => exact ⟨1, by simp, by simp only [bits, List.flatMap_nil, List.length_nil, List.map_nil,
      List.reverse_nil, List.nil_append, List.append_nil, Nat.zero_add]; rfl⟩
  | cons b values ih =>
      obtain ⟨a, ha, ht⟩ := step_run b values base word ((bits values).length + spare) left right
      obtain ⟨t, hb, hu⟩ := ih (word ++ glyph (bitToSymbol b)) (bitToSymbol b :: left) (by
        simp only [bits_cons, List.length_append, glyph_length] at hlimit ⊢; omega)
      have hm := Nat.mul_le_mul_left values.length
        (show 8 * base + 8 * limit + 2 * values.length + 39 ≤ 8 * base + 8 * limit + 2 * (values.length + 1) + 39 by omega)
      refine ⟨a + t, ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · simpa only [bits_cons, List.length_append, glyph_length, List.length_cons, List.map_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using chain ht hu

theorem run (values : BitString) (base : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime base values.length word.length ∧
      steps machine ⟨.running machine.start, cursor values base word (4 * values.length + spare) left right⟩ k =
        ⟨.halted .accept, layout base (word ++ bits values) spare ((values.map bitToSymbol).reverse ++ left) right⟩ := by
  obtain ⟨k, hk, ht⟩ := run_uniform values base word spare (word.length + (bits values).length) left right (Nat.le_refl _)
  refine ⟨k, ?_, ?_⟩
  · simp only [bits_length] at hk
    have he : 8 * base + 8 * (word.length + 4 * values.length) + 2 * values.length + 39 =
        8 * base + 8 * word.length + 34 * values.length + 39 := by omega
    rw [he] at hk
    exact hk
  · simpa only [bits_length] using ht

def polynomial : Polynomial := [1, 39, 34]

theorem runtime_le (base count written n : Nat) (h : base + count + written ≤ n) :
    runtime base count written ≤ polynomial.eval n := by
  have hm := Nat.mul_le_mul (show count ≤ n by omega)
    (show 8 * base + 8 * written + 34 * count + 39 ≤ 34 * n + 39 by omega)
  simp only [runtime, polynomial, Polynomial.eval, Nat.mul_zero, Nat.add_zero]
  have he : n * (34 * n + 39) = n * (39 + n * 34) := by congr 1; omega
  omega

theorem run_blank_tail (values : BitString) (base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime base values.length word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, cursor values base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout base (word ++ bits values) 0 ((values.map bitToSymbol).reverse ++ left) []) := by
  obtain ⟨k, hk, ht⟩ := run values base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (BitLiteralStream.cursor_blank_tail _ _ _ (4 * values.length + 0) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 0 _)⟩

end PNP.Intuitionistic.SATArithmetic.CellBitmap
