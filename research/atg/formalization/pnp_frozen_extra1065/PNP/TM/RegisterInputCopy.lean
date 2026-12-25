import PNP.TM.ClockWindow
import PNP.TM.UnaryFieldScan

/-!
# Copy saved input across replay, spare, position, and window fields

The 36-state machine uses separate phases for the blank gap, retained unary
clock, spare zeros, active ones, and consumable clock. Every field and the
binary source are preserved, including empty fields. The destination grows
in the unused rightmost tape and feeds the window constructor directly.
-/

namespace PNP.TM.RegisterInputCopy

open PNP.Strings SegmentScan

def carry (phase : Fin 14) (b : Bool) : Fin 36 :=
  ⟨2 * phase.val + (if b then 2 else 1), by split <;> omega⟩

def machine : TM 36 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero => ⟨.running 1, .blank, .right⟩
    | 0, .one => ⟨.running 2, .blank, .right⟩
    | 0, .mark => ⟨.running 29, .mark, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 1, .mark => ⟨.running 3, .mark, .right⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .right⟩
    | 2, .mark => ⟨.running 4, .mark, .right⟩
    | 3, .blank => ⟨.running 3, s, .right⟩
    | 3, .mark => ⟨.running 5, .mark, .right⟩
    | 4, .blank => ⟨.running 4, s, .right⟩
    | 4, .mark => ⟨.running 6, .mark, .right⟩
    | 5, .one => ⟨.running 5, s, .right⟩
    | 5, .mark => ⟨.running 7, .mark, .right⟩
    | 6, .one => ⟨.running 6, s, .right⟩
    | 6, .mark => ⟨.running 8, .mark, .right⟩
    | 7, .zero => ⟨.running 7, s, .right⟩
    | 7, .mark => ⟨.running 9, .mark, .right⟩
    | 8, .zero => ⟨.running 8, s, .right⟩
    | 8, .mark => ⟨.running 10, .mark, .right⟩
    | 9, .one => ⟨.running 9, s, .right⟩
    | 9, .mark => ⟨.running 11, .mark, .right⟩
    | 10, .one => ⟨.running 10, s, .right⟩
    | 10, .mark => ⟨.running 12, .mark, .right⟩
    | 11, .one => ⟨.running 11, s, .right⟩
    | 11, .mark => ⟨.running 13, .mark, .right⟩
    | 12, .one => ⟨.running 12, s, .right⟩
    | 12, .mark => ⟨.running 14, .mark, .right⟩
    | 13, .zero | 13, .one => ⟨.running 13, s, .right⟩
    | 13, .blank => ⟨.running 15, .zero, .left⟩
    | 14, .zero | 14, .one => ⟨.running 14, s, .right⟩
    | 14, .blank => ⟨.running 16, .one, .left⟩
    | 15, .zero | 15, .one => ⟨.running 15, s, .left⟩
    | 15, .mark => ⟨.running 17, .mark, .left⟩
    | 16, .zero | 16, .one => ⟨.running 16, s, .left⟩
    | 16, .mark => ⟨.running 18, .mark, .left⟩
    | 17, .one => ⟨.running 17, s, .left⟩
    | 17, .mark => ⟨.running 19, .mark, .left⟩
    | 18, .one => ⟨.running 18, s, .left⟩
    | 18, .mark => ⟨.running 20, .mark, .left⟩
    | 19, .one => ⟨.running 19, s, .left⟩
    | 19, .mark => ⟨.running 21, .mark, .left⟩
    | 20, .one => ⟨.running 20, s, .left⟩
    | 20, .mark => ⟨.running 22, .mark, .left⟩
    | 21, .zero => ⟨.running 21, s, .left⟩
    | 21, .mark => ⟨.running 23, .mark, .left⟩
    | 22, .zero => ⟨.running 22, s, .left⟩
    | 22, .mark => ⟨.running 24, .mark, .left⟩
    | 23, .one => ⟨.running 23, s, .left⟩
    | 23, .mark => ⟨.running 25, .mark, .left⟩
    | 24, .one => ⟨.running 24, s, .left⟩
    | 24, .mark => ⟨.running 26, .mark, .left⟩
    | 25, .blank => ⟨.running 25, s, .left⟩
    | 25, .mark => ⟨.running 27, .mark, .left⟩
    | 26, .blank => ⟨.running 26, s, .left⟩
    | 26, .mark => ⟨.running 28, .mark, .left⟩
    | 27, .zero | 27, .one => ⟨.running 27, s, .left⟩
    | 27, .blank => ⟨.running 0, .zero, .right⟩
    | 28, .zero | 28, .one => ⟨.running 28, s, .left⟩
    | 28, .blank => ⟨.running 0, .one, .right⟩
    | 29, .blank => ⟨.running 29, s, .right⟩
    | 29, .mark => ⟨.running 30, .mark, .right⟩
    | 30, .one => ⟨.running 30, s, .right⟩
    | 30, .mark => ⟨.running 31, .mark, .right⟩
    | 31, .zero => ⟨.running 31, s, .right⟩
    | 31, .mark => ⟨.running 32, .mark, .right⟩
    | 32, .one => ⟨.running 32, s, .right⟩
    | 32, .mark => ⟨.running 33, .mark, .right⟩
    | 33, .one => ⟨.running 33, s, .right⟩
    | 33, .mark => ⟨.running 34, .mark, .right⟩
    | 34, .zero | 34, .one => ⟨.running 34, s, .right⟩
    | 34, .blank => ⟨.running 35, .mark, .left⟩
    | 35, .zero | 35, .one => ⟨.running 35, s, .left⟩
    | 35, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def bridge (gap first spare index second : Nat) : List Symbol :=
  List.replicate gap .blank ++ .mark :: (List.replicate first .one ++
    .mark :: (List.replicate spare .zero ++ .mark :: (List.replicate index .one ++
      .mark :: (List.replicate second .one ++ [.mark]))))

def layout (pre rest : BitString) (gap first spare index second : Nat) (older : List Symbol) : Tape :=
  fromRight ((pre.map bitToSymbol).reverse ++ .mark :: older)
    (rest.map bitToSymbol ++ .mark :: (bridge gap first spare index second ++ pre.map bitToSymbol))

def olderFrame (input : BitString) (gap first spare index : Nat) (older : List Symbol) : List Symbol :=
  List.replicate index .one ++ .mark :: (List.replicate spare .zero ++ .mark ::
    (List.replicate first .one ++ .mark :: (List.replicate gap .blank ++
      .mark :: ((input.map bitToSymbol).reverse ++ .mark :: older))))

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem bridge_right (qG qF qZ qI qS qOut : Fin 36) (gap first spare index second : Nat)
    (left right : List Symbol)
    (hg : machine.transition qG .blank = ⟨.running qG, .blank, .right⟩)
    (hg' : machine.transition qG .mark = ⟨.running qF, .mark, .right⟩)
    (hf : machine.transition qF .one = ⟨.running qF, .one, .right⟩)
    (hf' : machine.transition qF .mark = ⟨.running qZ, .mark, .right⟩)
    (hz : machine.transition qZ .zero = ⟨.running qZ, .zero, .right⟩)
    (hz' : machine.transition qZ .mark = ⟨.running qI, .mark, .right⟩)
    (hi : machine.transition qI .one = ⟨.running qI, .one, .right⟩)
    (hi' : machine.transition qI .mark = ⟨.running qS, .mark, .right⟩)
    (hs : machine.transition qS .one = ⟨.running qS, .one, .right⟩)
    (hs' : machine.transition qS .mark = ⟨.running qOut, .mark, .right⟩) :
    steps machine ⟨.running qG, fromRight left (bridge gap first spare index second ++ right)⟩
      (gap + first + spare + index + second + 5) =
      ⟨.running qOut, fromRight ((bridge gap first spare index second).reverse ++ left) right⟩ := by
  let G := List.replicate gap Symbol.blank
  let F := List.replicate first Symbol.one
  let Z := List.replicate spare Symbol.zero
  let I := List.replicate index Symbol.one
  let S := List.replicate second Symbol.one
  have h0 := UnaryFieldScan.right machine qG qF .blank gap left
    (F ++ .mark :: (Z ++ .mark :: (I ++ .mark :: (S ++ .mark :: right)))) hg hg'
  have h1 := UnaryFieldScan.right machine qF qZ .one first (.mark :: (G ++ left))
    (Z ++ .mark :: (I ++ .mark :: (S ++ .mark :: right))) hf hf'
  have h2 := UnaryFieldScan.right machine qZ qI .zero spare (.mark :: (F ++ .mark :: (G ++ left)))
    (I ++ .mark :: (S ++ .mark :: right)) hz hz'
  have h3 := UnaryFieldScan.right machine qI qS .one index
    (.mark :: (Z ++ .mark :: (F ++ .mark :: (G ++ left)))) (S ++ .mark :: right) hi hi'
  have h4 := UnaryFieldScan.right machine qS qOut .one second
    (.mark :: (I ++ .mark :: (Z ++ .mark :: (F ++ .mark :: (G ++ left))))) right hs hs'
  have ht := chain (chain (chain (chain h0 h1) h2) h3) h4
  have htime : gap + 1 + (first + 1) + (spare + 1) + (index + 1) + (second + 1) =
      gap + first + spare + index + second + 5 := by omega
  simpa only [htime, bridge, List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate,
    List.append_assoc, List.cons_append, List.nil_append, G, F, Z, I, S] using ht

private theorem bridge_left (b : Bool) (gap first spare index second : Nat) (left right : List Symbol) :
    steps machine ⟨.running (carry 7 b), fromLeft ((bridge gap first spare index second).reverse ++ left) right⟩
      (gap + first + spare + index + second + 5) =
      ⟨.running (carry 12 b), fromLeft left (bridge gap first spare index second ++ right)⟩ := by
  let G := List.replicate gap Symbol.blank
  let F := List.replicate first Symbol.one
  let Z := List.replicate spare Symbol.zero
  let I := List.replicate index Symbol.one
  let S := List.replicate second Symbol.one
  have h0 := step_fromLeft machine (carry 7 b) .mark .mark (.running (carry 8 b))
    (S ++ .mark :: (I ++ .mark :: (Z ++ .mark :: (F ++ .mark :: (G ++ left))))) right (by cases b <;> rfl)
  have h1 := UnaryFieldScan.left machine (carry 8 b) (carry 9 b) .one .one second
    (I ++ .mark :: (Z ++ .mark :: (F ++ .mark :: (G ++ left)))) (.mark :: right)
    (by cases b <;> rfl) (by cases b <;> rfl)
  have h2 := UnaryFieldScan.left machine (carry 9 b) (carry 10 b) .one .one index
    (Z ++ .mark :: (F ++ .mark :: (G ++ left))) (.mark :: (S ++ .mark :: right))
    (by cases b <;> rfl) (by cases b <;> rfl)
  have h3 := UnaryFieldScan.left machine (carry 10 b) (carry 11 b) .zero .zero spare
    (F ++ .mark :: (G ++ left)) (.mark :: (I ++ .mark :: (S ++ .mark :: right)))
    (by cases b <;> rfl) (by cases b <;> rfl)
  have h4 := UnaryFieldScan.left machine (carry 11 b) (carry 12 b) .one .one first
    (G ++ left) (.mark :: (Z ++ .mark :: (I ++ .mark :: (S ++ .mark :: right))))
    (by cases b <;> rfl) (by cases b <;> rfl)
  have h5 := scan_left machine (carry 12 b) id G left
    (.mark :: (F ++ .mark :: (Z ++ .mark :: (I ++ .mark :: (S ++ .mark :: right))))) (by
      intro s hh; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hh; cases b <;> rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, G] at h5
  have ht := chain (chain (chain (chain (chain (j := 1) h0 h1) h2) h3) h4) h5
  have htime : 1 + (second + 1) + (index + 1) + (spare + 1) + (first + 1) + gap =
      gap + first + spare + index + second + 5 := by omega
  simpa only [htime, bridge, List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate,
    List.append_assoc, List.cons_append, List.nil_append, G, F, Z, I, S] using ht

theorem copy_bit (pre rest : BitString) (b : Bool) (gap first spare index second : Nat) (older : List Symbol) :
    steps machine ⟨.running 0, layout pre (b :: rest) gap first spare index second older⟩
      (2 * (pre.length + rest.length + gap + first + spare + index + second) + 15) =
      ⟨.running 0, layout (pre ++ [b]) rest gap first spare index second older⟩ := by
  let L := (pre.map bitToSymbol).reverse ++ .mark :: older
  let R := .mark :: (bridge gap first spare index second ++ pre.map bitToSymbol)
  have h0 := step_right machine 0 (bitToSymbol b) .blank (.running (carry 0 b)) L
    (rest.map bitToSymbol ++ R) (by cases b <;> rfl)
  have h1 := scan_right machine (carry 0 b) id (rest.map bitToSymbol) (.blank :: L) R (by
    intro s hh; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hh; cases b <;> cases a <;> rfl)
  let A := (rest.map bitToSymbol).reverse ++ .blank :: L
  have h2 := step_right machine (carry 0 b) .mark .mark (.running (carry 1 b)) A
    (bridge gap first spare index second ++ pre.map bitToSymbol) (by cases b <;> rfl)
  have h3 := bridge_right (carry 1 b) (carry 2 b) (carry 3 b) (carry 4 b) (carry 5 b) (carry 6 b)
    gap first spare index second (.mark :: A) (pre.map bitToSymbol)
    (by cases b <;> rfl) (by cases b <;> rfl) (by cases b <;> rfl) (by cases b <;> rfl)
    (by cases b <;> rfl) (by cases b <;> rfl) (by cases b <;> rfl) (by cases b <;> rfl)
    (by cases b <;> rfl) (by cases b <;> rfl)
  let B := (bridge gap first spare index second).reverse ++ .mark :: A
  have h4 := scan_right machine (carry 6 b) id (pre.map bitToSymbol) B [] (by
    intro s hh; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hh; cases b <;> cases a <;> rfl)
  have h5 := step_left machine (carry 6 b) .blank (bitToSymbol b) (.running (carry 7 b))
    ((pre.map bitToSymbol).reverse ++ B) [] (by cases b <;> rfl)
  have h6 := scan_left machine (carry 7 b) id (pre.map bitToSymbol).reverse B [bitToSymbol b] (by
    intro s hh; obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hh); cases b <;> cases a <;> rfl)
  have h7 := bridge_left b gap first spare index second (.mark :: A) (pre.map bitToSymbol ++ [bitToSymbol b])
  have h8 := step_fromLeft machine (carry 12 b) .mark .mark (.running (carry 13 b)) A
    (bridge gap first spare index second ++ (pre.map bitToSymbol ++ [bitToSymbol b])) (by cases b <;> rfl)
  have h9 := scan_left machine (carry 13 b) id (rest.map bitToSymbol).reverse (.blank :: L)
    (.mark :: (bridge gap first spare index second ++ (pre.map bitToSymbol ++ [bitToSymbol b]))) (by
      intro s hh; obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hh); cases b <;> cases a <;> rfl)
  have h10 := step_right machine (carry 13 b) .blank (bitToSymbol b) (.running 0) L
    (rest.map bitToSymbol ++ .mark :: (bridge gap first spare index second ++ (pre.map bitToSymbol ++ [bitToSymbol b])))
    (by cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map, List.append_nil] at h1 h4 h6 h9
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (j := 1) h0 h1)
    (k := 1) h2) h3) h4) (k := 1) h5) h6) h7) (k := 1) h8) h9) (k := 1) h10
  have htime : 1 + rest.length + 1 + (gap + first + spare + index + second + 5) + pre.length + 1 + pre.length +
      (gap + first + spare + index + second + 5) + 1 + rest.length + 1 =
        2 * (pre.length + rest.length + gap + first + spare + index + second) + 15 := by omega
  simpa only [htime, layout, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, List.append_assoc, L, R] using ht

theorem copy_to_separator (pre rest : BitString) (gap first spare index second : Nat) (older : List Symbol) :
    steps machine ⟨.running 0, layout pre rest gap first spare index second older⟩
      (rest.length * (2 * (pre.length + rest.length + gap + first + spare + index + second) + 13)) =
      ⟨.running 0, layout (pre ++ rest) [] gap first spare index second older⟩ := by
  induction rest generalizing pre with
  | nil => simp
  | cons b rest ih =>
    have ht := chain (copy_bit pre rest b gap first spare index second older) (ih (pre ++ [b]))
    have htime : 2 * (pre.length + rest.length + gap + first + spare + index + second) + 15 +
        rest.length * (2 * ((pre ++ [b]).length + rest.length + gap + first + spare + index + second) + 13) =
        (b :: rest).length * (2 * (pre.length + (b :: rest).length + gap + first + spare + index + second) + 13) := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    rw [htime] at ht
    simpa only [List.append_assoc, List.singleton_append] using ht

theorem finish_exact (input : BitString) (gap first spare index second : Nat) (older : List Symbol) :
    steps machine ⟨.running 0, layout input [] gap first spare index second older⟩
      (gap + first + spare + index + second + 2 * input.length + 8) =
      ⟨.halted .accept, ClockWindow.inputTape input second (olderFrame input gap first spare index older)⟩ := by
  let L := (input.map bitToSymbol).reverse ++ .mark :: older
  have h0 := step_right machine 0 .mark .mark (.running 29) L
    (bridge gap first spare index second ++ input.map bitToSymbol) rfl
  have h1 := bridge_right 29 30 31 32 33 34 gap first spare index second (.mark :: L) (input.map bitToSymbol)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let B := (bridge gap first spare index second).reverse ++ .mark :: L
  have h2 := scan_right machine 34 id (input.map bitToSymbol) B [] (by
    intro s hh; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hh; cases b <;> rfl)
  have h3 := step_left machine 34 .blank .mark (.running 35) ((input.map bitToSymbol).reverse ++ B) [] rfl
  have h4 := scan_left machine 35 id (input.map bitToSymbol).reverse B [.mark] (by
    intro s hh; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hh); cases b <;> rfl)
  have he : step machine ⟨.running 35, fromLeft B (input.map bitToSymbol ++ [.mark])⟩ =
      ⟨.halted .accept, ClockWindow.inputTape input second (olderFrame input gap first spare index older)⟩ := by
    simp only [B, bridge, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.reverse_replicate, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map, List.append_nil] at h2 h4
  have ht := chain (chain (chain (chain (chain (j := 1) h0 h1) h2) (k := 1) h3) h4) (k := 1) he
  have htime : 1 + (gap + first + spare + index + second + 5) + input.length + 1 + input.length + 1 =
      gap + first + spare + index + second + 2 * input.length + 8 := by omega
  exact htime ▸ ht

def time (length gap first spare index second : Nat) : Nat :=
  length * (2 * (length + gap + first + spare + index + second) + 13) + gap + first + spare + index + second + 2 * length + 8

theorem run_exact (input : BitString) (gap first spare index second : Nat) (older : List Symbol) :
    steps machine ⟨.running machine.start, layout [] input gap first spare index second older⟩
      (time input.length gap first spare index second) =
      ⟨.halted .accept, ClockWindow.inputTape input second (olderFrame input gap first spare index older)⟩ := by
  have ht := chain (copy_to_separator [] input gap first spare index second older) (finish_exact input gap first spare index second older)
  simpa only [time, List.length_nil, List.nil_append, Nat.zero_add, Nat.add_assoc] using ht

end PNP.TM.RegisterInputCopy
