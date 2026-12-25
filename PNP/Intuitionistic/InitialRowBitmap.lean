import PNP.Intuitionistic.BitmapPrefix

/-! A fixed 304-state generator for all initial-row bits. Five unary counts
specify the two one-hot fields and blank padding; the tape symbols themselves
are read from the binary input. Constructing these counters from a parsed
instance remains a separate frontend obligation. -/
namespace PNP.Intuitionistic.SATArithmetic.InitialRowBitmap

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.Complexity
open PNP.TM.RemoteUnaryAppend

def headSuffix : TM 184 := seq (BitmapPrefix.repeatBits 1 false) InitialCellBitmap.machine
def headPivot : TM 201 := seq (BitmapPrefix.across 2 true) headSuffix
def headPrefix : TM 223 := seq (BitmapPrefix.repeatBits 2 false) headPivot
def stateSuffix : TM 249 := seq (BitmapPrefix.repeatBits 3 false) headPrefix
def statePivot : TM 274 := seq (BitmapPrefix.across 4 true) stateSuffix
def machine : TM 304 := seq (BitmapPrefix.repeatBits 4 false) statePivot

def prefixBits (a b c d : Nat) : BitString :=
  List.replicate a false ++ [true] ++ List.replicate b false ++
    List.replicate c false ++ [true] ++ List.replicate d false

def bits (a b c d padding : Nat) (input : BitString) : BitString :=
  prefixBits a b c d ++ InitialCellBitmap.bits padding input

def frame (a b c d padding : Nat) (input : BitString) (left : List Symbol) : List Symbol :=
  BinarySpan.frame input (innerFrame padding (innerFrame d (innerFrame c (innerFrame b (innerFrame a left)))))

def runtime (a b c d padding inputLength base written : Nat) : Nat :=
  BitmapPrefix.repeatRuntime [b, c, d, padding] a inputLength base written +
  (2 * (b + c + d + padding) + 16 + 2 * inputLength + 2 * base + 2 * (written + a) + 9) +
  BitmapPrefix.repeatRuntime [c, d, padding] b inputLength base (written + a + 1) +
  BitmapPrefix.repeatRuntime [d, padding] c inputLength base (written + a + 1 + b) +
  (2 * (d + padding) + 8 + 2 * inputLength + 2 * base + 2 * (written + a + 1 + b + c) + 9) +
  BitmapPrefix.repeatRuntime [padding] d inputLength base (written + a + 1 + b + c + 1) +
  InitialCellBitmap.runtime padding inputLength base (written + a + 1 + b + c + 1 + d)

theorem prefixBits_length (a b c d : Nat) : (prefixBits a b c d).length = a + b + c + d + 2 := by
  simp only [prefixBits, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem bits_length (a b c d padding : Nat) (input : BitString) :
    (bits a b c d padding input).length = a + b + c + d + 8 * padding + 4 * input.length + 10 := by
  simp only [bits, List.length_append, prefixBits_length, InitialCellBitmap.bits_length]
  omega

theorem run (a b c d padding : Nat) (input : BitString) (base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime a b c d padding input.length base word.length ∧
      steps machine ⟨.running machine.start,
        BitmapPrefix.tape [a, b, c, d, padding] input base word ((bits a b c d padding input).length + spare) left right⟩ k =
        ⟨.halted .accept, layout base (word ++ bits a b c d padding input) spare (frame a b c d padding input left) right⟩ := by
  let f1 := innerFrame a left
  let f2 := innerFrame b f1
  let f3 := innerFrame c f2
  let f4 := innerFrame d f3
  let w1 := word ++ List.replicate a false
  let w2 := w1 ++ [true]
  let w3 := w2 ++ List.replicate b false
  let w4 := w3 ++ List.replicate c false
  let w5 := w4 ++ [true]
  let w6 := w5 ++ List.replicate d false
  let cap := (InitialCellBitmap.bits padding input).length + spare
  obtain ⟨j0, hj0, hr0⟩ := InitialCellBitmap.run padding input base w6 spare f4 right
  obtain ⟨j1, hj1, hr1⟩ := BitmapPrefix.repeat_run [padding] false d input base w5 cap f3 right
  obtain ⟨k1, hk1, ht1⟩ := seq_bounded_runs (BitmapPrefix.repeatBits 1 false) InitialCellBitmap.machine _ _ _ j1 j0 .accept hr1 hr0
  obtain ⟨j2, hj2, hr2⟩ := BitmapPrefix.across_run [d, padding] true input base w4 (d + cap) f3 right
  obtain ⟨k2, hk2, ht2⟩ := seq_bounded_runs (BitmapPrefix.across 2 true) headSuffix _ _ _ j2 k1 .accept hr2 ht1
  obtain ⟨j3, hj3, hr3⟩ := BitmapPrefix.repeat_run [d, padding] false c input base w3 (d + cap + 1) f2 right
  obtain ⟨k3, hk3, ht3⟩ := seq_bounded_runs (BitmapPrefix.repeatBits 2 false) headPivot _ _ _ j3 k2 .accept hr3 ht2
  obtain ⟨j4, hj4, hr4⟩ := BitmapPrefix.repeat_run [c, d, padding] false b input base w2 (c + (d + cap + 1)) f1 right
  obtain ⟨k4, hk4, ht4⟩ := seq_bounded_runs (BitmapPrefix.repeatBits 3 false) headPrefix _ _ _ j4 k3 .accept hr4 ht3
  obtain ⟨j5, hj5, hr5⟩ := BitmapPrefix.across_run [b, c, d, padding] true input base w1 (b + (c + (d + cap + 1))) f1 right
  obtain ⟨k5, hk5, ht5⟩ := seq_bounded_runs (BitmapPrefix.across 4 true) stateSuffix _ _ _ j5 k4 .accept hr5 ht4
  obtain ⟨j6, hj6, hr6⟩ := BitmapPrefix.repeat_run [b, c, d, padding] false a input base word (b + (c + (d + cap + 1)) + 1) left right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (BitmapPrefix.repeatBits 4 false) statePivot _ _ _ j6 k5 .accept hr6 ht5
  refine ⟨k, ?_, ?_⟩
  · simp only [w1, w2, w3, w4, w5, w6, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add] at hj0 hj1 hj2 hj3 hj4 hj5
    have hsum : b + (c + (d + padding)) = b + c + d + padding := by omega
    rw [hsum] at hj5
    simp only [runtime]
    omega
  · have hcap : a + (b + (c + (d + cap + 1)) + 1) = (bits a b c d padding input).length + spare := by
      simp only [cap, bits, List.length_append, prefixBits_length]; omega
    simpa only [hcap, w1, w2, w3, w4, w5, w6, f1, f2, f3, f4, frame, bits, prefixBits, List.append_assoc] using hr

def polynomial : Polynomial := Polynomial.add
  (Polynomial.compose InitialCellBitmap.polynomial [2, 1]) [66, 41, 4]

theorem runtime_le (a b c d padding inputLength base written n : Nat)
    (h : a + b + c + d + padding + inputLength + base + written ≤ n) :
    runtime a b c d padding inputLength base written ≤ polynomial.eval n := by
  have hrepeat (fields : List Nat) (count length index w : Nat)
      (hsize : fields.sum + count + length + index + w ≤ n + 2) (hdepth : fields.length ≤ 4) :
      BitmapPrefix.repeatRuntime fields count length index w ≤ count * (4 * n + 37) + 2 := by
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    omega
  have h1 := hrepeat [b,c,d,padding] a inputLength base written (by simp; omega) (by simp)
  have h2 := hrepeat [c,d,padding] b inputLength base (written+a+1) (by simp; omega) (by simp)
  have h3 := hrepeat [d,padding] c inputLength base (written+a+1+b) (by simp; omega) (by simp)
  have h4 := hrepeat [padding] d inputLength base (written+a+1+b+c+1) (by simp; omega) (by simp)
  have hc := InitialCellBitmap.runtime_le padding inputLength base (written+a+1+b+c+1+d) (n+2) (by omega)
  have hm := Nat.mul_le_mul_right (4*n+37) (show a+b+c+d ≤ n by omega)
  simp only [Nat.add_mul] at hm
  have hp : Polynomial.eval [66,41,4] n = n * (4*n+37) + 4*n + 66 := by
    simp only [Polynomial.eval, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_comm]
    omega
  rw [polynomial, Polynomial.eval_add, Polynomial.eval_compose, hp]
  have he : Polynomial.eval [2,1] n = n+2 := by simp [Polynomial.eval, Nat.add_comm]
  rw [he]
  simp only [runtime]
  omega

theorem run_blank_tail (a b c d padding : Nat) (input : BitString) (base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime a b c d padding input.length base word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, BitmapPrefix.tape [a,b,c,d,padding] input base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout base (word ++ bits a b c d padding input) 0 (frame a b c d padding input left) []) := by
  obtain ⟨k, hk, ht⟩ := run a b c d padding input base word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (BitmapPrefix.tape_blank_tail _ _ _ _ ((bits a b c d padding input).length + 0) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (layout_blank_tail _ _ 0 _)⟩

theorem oneHot_split (before after : Nat) :
    (List.range (before + after + 1)).map (fun j => decide (j = before)) =
      List.replicate before false ++ [true] ++ List.replicate after false := by
  have hpre : ((List.range before).map fun j => decide (j = before)) = List.replicate before false := by
    have he : ((List.range before).map fun j => decide (j = before)) = (List.range before).map (fun _ => false) := by
      apply List.map_congr_left
      intro j hj
      have hn : j ≠ before := by have := List.mem_range.mp hj; omega
      simp [hn]
    rw [he, List.map_const', List.length_range]
  have hpost : ((List.range after).map fun j => decide (before + (j + 1) = before)) = List.replicate after false := by
    simp [List.map_const']
  rw [show before + after + 1 = before + (after + 1) by omega, List.range_add]
  simp only [List.map_append, List.map_map]
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero, decide_true, Nat.succ_eq_add_one]
  rw [hpre, hpost]
  simp only [List.append_assoc, List.singleton_append]

theorem cell_fields (cells : List Symbol) :
    cells.flatMap CellBitmap.glyph = (List.range (4 * cells.length)).map
      (fun j => decide (j % 4 = Encoding.encodeSymbol (Tape.getAt cells (j / 4)))) := by
  induction cells with
  | nil => rfl
  | cons s cells ih =>
      have hlen : 4 * (s :: cells).length = 4 + 4 * cells.length := by simp; omega
      rw [hlen, List.range_add, List.map_append, List.map_map]
      have hfirst : ((List.range 4).map fun j => decide (j % 4 = Encoding.encodeSymbol (Tape.getAt (s :: cells) (j / 4)))) =
          CellBitmap.glyph s := by
        rw [CellBitmap.glyph_encoding]
        apply List.map_congr_left
        intro j hj
        have hj4 := List.mem_range.mp hj
        have hd : j / 4 = 0 := by omega
        have hm : j % 4 = j := by omega
        simp only [hd, hm, Tape.getAt]
      have hrest : ((List.range (4 * cells.length)).map
          ((fun j => decide (j % 4 = Encoding.encodeSymbol (Tape.getAt (s :: cells) (j / 4)))) ∘ (fun j => 4 + j))) =
          (List.range (4 * cells.length)).map (fun j => decide (j % 4 = Encoding.encodeSymbol (Tape.getAt cells (j / 4)))) := by
        apply List.map_congr_left
        intro j _
        have hd : (4 + j) / 4 = j / 4 + 1 := by omega
        have hm : (4 + j) % 4 = j % 4 := by omega
        simp only [Function.comp_def, hd, hm, Tape.getAt]
      rw [hfirst, hrest, ← ih]
      rfl

theorem row_fields (width : Nat) (c : Config n) (hw : (FiniteWindow.cells c.tape).length = width) :
    PinnedRowSource.values width c =
      (List.range (n+2)).map (fun j => decide (j = Encoding.encodeMachineState c.state)) ++
      (List.range width).map (fun j => decide (j = FiniteWindow.position c.tape)) ++
      (FiniteWindow.cells c.tape).flatMap CellBitmap.glyph := by
  have hs : (List.range (n+2)).map (TableauRow.encode width c) =
      (List.range (n+2)).map (fun j => decide (j = Encoding.encodeMachineState c.state)) := by
    apply List.map_congr_left
    intro j hj
    exact TableauRow.encode_state width c j (List.mem_range.mp hj)
  have hh : (List.range width).map (fun j => TableauRow.encode width c (n+2+j)) =
      (List.range width).map (fun j => decide (j = FiniteWindow.position c.tape)) := by
    apply List.map_congr_left
    intro j hj
    exact TableauRow.encode_head width c j (List.mem_range.mp hj)
  have hc : (List.range (4*width)).map (fun j => TableauRow.encode width c (n+2+width+j)) =
      (FiniteWindow.cells c.tape).flatMap CellBitmap.glyph := by
    rw [cell_fields, hw]
    apply List.map_congr_left
    intro j _
    have hlow : ¬ n+2+width+j < n+2 := by omega
    have hhigh : ¬ n+2+width+j < n+2+width := by omega
    have hsub : n+2+width+j-(n+2+width) = j := by omega
    simp only [TableauRow.encode, hlow, hhigh, ↓reduceIte, hsub]
  unfold PinnedRowSource.values
  rw [show TableauHistory.rowWidth n width = (n+2+width) + 4*width by simp only [TableauHistory.rowWidth]; omega]
  rw [List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, Function.comp_def]
  rw [hs, hh, hc]

theorem initial_position (M : EffNTM n) (input : BitString) (clock : Nat) :
    FiniteWindow.position (WindowHistory.initial M input clock).tape = clock + 2 := by
  cases input <;> simp [WindowHistory.initial, TapeWindow.tape, fromRight, FiniteWindow.position, List.replicate_succ]
  <;> omega

theorem bits_initial (M : EffNTM n) (input : BitString) (clock : Nat) :
    bits M.start.val (n+1-M.start.val) (clock+2) (input.length+clock+1) (clock+1) input =
      PinnedRowSource.values (WindowHistory.width input clock) (WindowHistory.initial M input clock) := by
  rw [row_fields _ _ (WindowHistory.initial_width M input clock), initial_position]
  have hs : M.start.val + (n+1-M.start.val) + 1 = n+2 := by have := M.start.isLt; omega
  have hh : (clock+2) + (input.length+clock+1) + 1 = WindowHistory.width input clock := by
    simp only [WindowHistory.width]; omega
  have hstate := oneHot_split M.start.val (n+1-M.start.val)
  rw [hs] at hstate
  have hhead := oneHot_split (clock+2) (input.length+clock+1)
  rw [hh] at hhead
  rw [← InitialCellBitmap.bits_initial_cells M input clock]
  simp only [WindowHistory.initial, Encoding.encodeMachineState]
  rw [hstate, hhead]
  simp only [bits, prefixBits, List.append_assoc]

def initialPolynomial : Polynomial := Polynomial.compose polynomial [5,3]

theorem initialRuntime_le (M : EffNTM n) (inputLength clock base written : Nat) :
    runtime M.start.val (n+1-M.start.val) (clock+2) (inputLength+clock+1) (clock+1) inputLength base written ≤
      initialPolynomial.eval (n+clock+inputLength+base+written) := by
  rw [initialPolynomial, Polynomial.eval_compose]
  apply runtime_le
  have hs := M.start.isLt
  simp only [Polynomial.eval]
  omega

/-- Generate the exact canonical row from input symbols and the five prepared
numeric fields, with a bound in the state count, clock and input/output sizes. -/
theorem initial_run (M : EffNTM n) (input : BitString) (clock base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ initialPolynomial.eval (n+clock+input.length+base+word.length) ∧
      steps machine ⟨.running machine.start,
        BitmapPrefix.tape [M.start.val,n+1-M.start.val,clock+2,input.length+clock+1,clock+1] input base word
          (TableauHistory.rowWidth n (WindowHistory.width input clock) + spare) left right⟩ k =
        ⟨.halted .accept, layout base
          (word ++ PinnedRowSource.values (WindowHistory.width input clock) (WindowHistory.initial M input clock)) spare
          (frame M.start.val (n+1-M.start.val) (clock+2) (input.length+clock+1) (clock+1) input left) right⟩ := by
  obtain ⟨k, hk, ht⟩ := run M.start.val (n+1-M.start.val) (clock+2) (input.length+clock+1) (clock+1) input base word spare left right
  refine ⟨k, Nat.le_trans hk (initialRuntime_le M input.length clock base word.length), ?_⟩
  simpa only [bits_initial, PinnedRowSource.values_length] using ht

theorem initial_run_blank_tail (M : EffNTM n) (input : BitString) (clock base : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ initialPolynomial.eval (n+clock+input.length+base+word.length) ∧ ∃ actual,
      steps machine ⟨.running machine.start,
        BitmapPrefix.tape [M.start.val,n+1-M.start.val,clock+2,input.length+clock+1,clock+1] input base word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (layout base (word ++ PinnedRowSource.values (WindowHistory.width input clock) (WindowHistory.initial M input clock)) 0
          (frame M.start.val (n+1-M.start.val) (clock+2) (input.length+clock+1) (clock+1) input left) []) := by
  obtain ⟨k, hk, actual, ha, he⟩ := run_blank_tail M.start.val (n+1-M.start.val) (clock+2) (input.length+clock+1) (clock+1) input base word left
  exact ⟨k, Nat.le_trans hk (initialRuntime_le M input.length clock base word.length), actual, ha, by rwa [bits_initial] at he⟩

end PNP.Intuitionistic.SATArithmetic.InitialRowBitmap
