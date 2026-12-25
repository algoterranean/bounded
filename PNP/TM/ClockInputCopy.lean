import PNP.TM.ClockWindow

/-!
# Copy binary input across a gap and two retained unary fields

The 26-state copier traverses each structural field in a separate control
phase. It preserves the binary source, gap, unary fields, and older frame,
appending a copy in the unused rightmost tape region. There is no supplied
destination capacity. The accepting head is the mark before the new copy;
the final unary field can therefore feed `ClockWindow` directly.
-/

namespace PNP.TM.ClockInputCopy

open PNP.Strings SegmentScan

def carry (phase : Fin 10) (b : Bool) : Fin 26 :=
  ⟨2 * phase.val + (if b then 2 else 1), by split <;> omega⟩

def machine : TM 26 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero => ⟨.running 1, .blank, .right⟩
    | 0, .one => ⟨.running 2, .blank, .right⟩
    | 0, .mark => ⟨.running 21, .mark, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .right⟩
    | 1, .mark => ⟨.running 3, .mark, .right⟩
    | 2, .mark => ⟨.running 4, .mark, .right⟩
    | 3, .blank => ⟨.running 3, .blank, .right⟩
    | 4, .blank => ⟨.running 4, .blank, .right⟩
    | 3, .mark => ⟨.running 5, .mark, .right⟩
    | 4, .mark => ⟨.running 6, .mark, .right⟩
    | 5, .one => ⟨.running 5, .one, .right⟩
    | 6, .one => ⟨.running 6, .one, .right⟩
    | 5, .mark => ⟨.running 7, .mark, .right⟩
    | 6, .mark => ⟨.running 8, .mark, .right⟩
    | 7, .one => ⟨.running 7, .one, .right⟩
    | 8, .one => ⟨.running 8, .one, .right⟩
    | 7, .mark => ⟨.running 9, .mark, .right⟩
    | 8, .mark => ⟨.running 10, .mark, .right⟩
    | 9, .zero | 9, .one => ⟨.running 9, s, .right⟩
    | 10, .zero | 10, .one => ⟨.running 10, s, .right⟩
    | 9, .blank => ⟨.running 11, .zero, .left⟩
    | 10, .blank => ⟨.running 12, .one, .left⟩
    | 11, .zero | 11, .one => ⟨.running 11, s, .left⟩
    | 12, .zero | 12, .one => ⟨.running 12, s, .left⟩
    | 11, .mark => ⟨.running 13, .mark, .left⟩
    | 12, .mark => ⟨.running 14, .mark, .left⟩
    | 13, .one => ⟨.running 13, .one, .left⟩
    | 14, .one => ⟨.running 14, .one, .left⟩
    | 13, .mark => ⟨.running 15, .mark, .left⟩
    | 14, .mark => ⟨.running 16, .mark, .left⟩
    | 15, .one => ⟨.running 15, .one, .left⟩
    | 16, .one => ⟨.running 16, .one, .left⟩
    | 15, .mark => ⟨.running 17, .mark, .left⟩
    | 16, .mark => ⟨.running 18, .mark, .left⟩
    | 17, .blank => ⟨.running 17, .blank, .left⟩
    | 18, .blank => ⟨.running 18, .blank, .left⟩
    | 17, .mark => ⟨.running 19, .mark, .left⟩
    | 18, .mark => ⟨.running 20, .mark, .left⟩
    | 19, .zero | 19, .one => ⟨.running 19, s, .left⟩
    | 20, .zero | 20, .one => ⟨.running 20, s, .left⟩
    | 19, .blank => ⟨.running 0, .zero, .right⟩
    | 20, .blank => ⟨.running 0, .one, .right⟩
    | 21, .blank => ⟨.running 21, .blank, .right⟩
    | 21, .mark => ⟨.running 22, .mark, .right⟩
    | 22, .one => ⟨.running 22, .one, .right⟩
    | 22, .mark => ⟨.running 23, .mark, .right⟩
    | 23, .one => ⟨.running 23, .one, .right⟩
    | 23, .mark => ⟨.running 24, .mark, .right⟩
    | 24, .zero | 24, .one => ⟨.running 24, s, .right⟩
    | 24, .blank => ⟨.running 25, .mark, .left⟩
    | 25, .zero | 25, .one => ⟨.running 25, s, .left⟩
    | 25, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def bridge (gap first second : Nat) : List Symbol :=
  List.replicate gap .blank ++ .mark :: (List.replicate first .one ++
    .mark :: (List.replicate second .one ++ [.mark]))

def layout (pre rest : BitString) (gap first second : Nat) (older : List Symbol) : Tape :=
  fromRight ((pre.map bitToSymbol).reverse ++ .mark :: older)
    (rest.map bitToSymbol ++ .mark :: (bridge gap first second ++ pre.map bitToSymbol))

def olderFrame (input : BitString) (gap first : Nat) (older : List Symbol) : List Symbol :=
  List.replicate first .one ++ .mark :: (List.replicate gap .blank ++
    .mark :: ((input.map bitToSymbol).reverse ++ .mark :: older))

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem bridge_right (qG qF qS qOut : Fin 26) (gap first second : Nat) (left right : List Symbol)
    (hg : machine.transition qG .blank = ⟨.running qG, .blank, .right⟩)
    (hg' : machine.transition qG .mark = ⟨.running qF, .mark, .right⟩)
    (hf : machine.transition qF .one = ⟨.running qF, .one, .right⟩)
    (hf' : machine.transition qF .mark = ⟨.running qS, .mark, .right⟩)
    (hs : machine.transition qS .one = ⟨.running qS, .one, .right⟩)
    (hs' : machine.transition qS .mark = ⟨.running qOut, .mark, .right⟩) :
    steps machine ⟨.running qG, fromRight left (bridge gap first second ++ right)⟩ (gap + first + second + 3) =
      ⟨.running qOut, fromRight ((bridge gap first second).reverse ++ left) right⟩ := by
  let G := List.replicate gap Symbol.blank
  let F := List.replicate first Symbol.one
  let S := List.replicate second Symbol.one
  have h0 := scan_right machine qG id G left (.mark :: (F ++ .mark :: (S ++ .mark :: right))) (by
    intro s hh; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hh; exact hg)
  have h1 := step_right machine qG .mark .mark (.running qF) (G ++ left) (F ++ .mark :: (S ++ .mark :: right)) hg'
  have h2 := scan_right machine qF id F (.mark :: (G ++ left)) (.mark :: (S ++ .mark :: right)) (by
    intro s hh; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hh; exact hf)
  have h3 := step_right machine qF .mark .mark (.running qS) (F ++ .mark :: (G ++ left)) (S ++ .mark :: right) hf'
  have h4 := scan_right machine qS id S (.mark :: (F ++ .mark :: (G ++ left))) (.mark :: right) (by
    intro s hh; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hh; exact hs)
  have h5 := step_right machine qS .mark .mark (.running qOut) (S ++ .mark :: (F ++ .mark :: (G ++ left))) right hs'
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, G, F, S] at h0 h2 h4
  have ht := chain (chain (chain (chain (chain h0 (k := 1) h1) h2) (k := 1) h3) h4) (k := 1) h5
  have htime : gap + 1 + first + 1 + second + 1 = gap + first + second + 3 := by omega
  simpa only [htime, bridge, List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate,
    List.append_assoc, List.cons_append, List.nil_append, G, F, S] using ht

private theorem bridge_left (b : Bool) (gap first second : Nat) (left right : List Symbol) :
    steps machine ⟨.running (carry 5 b), fromLeft ((bridge gap first second).reverse ++ left) right⟩
      (gap + first + second + 3) =
      ⟨.running (carry 8 b), fromLeft left (bridge gap first second ++ right)⟩ := by
  let G := List.replicate gap Symbol.blank
  let F := List.replicate first Symbol.one
  let S := List.replicate second Symbol.one
  have h0 := step_fromLeft machine (carry 5 b) .mark .mark (.running (carry 6 b))
    (S ++ .mark :: (F ++ .mark :: (G ++ left))) right (by cases b <;> rfl)
  have h1 := scan_left machine (carry 6 b) id S (.mark :: (F ++ .mark :: (G ++ left))) (.mark :: right) (by
    intro s hh; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hh; cases b <;> rfl)
  have h2 := step_fromLeft machine (carry 6 b) .mark .mark (.running (carry 7 b))
    (F ++ .mark :: (G ++ left)) (S ++ .mark :: right) (by cases b <;> rfl)
  have h3 := scan_left machine (carry 7 b) id F (.mark :: (G ++ left)) (.mark :: (S ++ .mark :: right)) (by
    intro s hh; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hh; cases b <;> rfl)
  have h4 := step_fromLeft machine (carry 7 b) .mark .mark (.running (carry 8 b))
    (G ++ left) (F ++ .mark :: (S ++ .mark :: right)) (by cases b <;> rfl)
  have h5 := scan_left machine (carry 8 b) id G left (.mark :: (F ++ .mark :: (S ++ .mark :: right))) (by
    intro s hh; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hh; cases b <;> rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, G, F, S] at h1 h3 h5
  have ht := chain (chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3) (k := 1) h4) h5
  have htime : 1 + second + 1 + first + 1 + gap = gap + first + second + 3 := by omega
  simpa only [htime, bridge, List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate,
    List.append_assoc, List.cons_append, List.nil_append, G, F, S] using ht

theorem copy_bit (pre rest : BitString) (b : Bool) (gap first second : Nat) (older : List Symbol) :
    steps machine ⟨.running 0, layout pre (b :: rest) gap first second older⟩
      (2 * (pre.length + rest.length + gap + first + second) + 11) =
      ⟨.running 0, layout (pre ++ [b]) rest gap first second older⟩ := by
  let L := (pre.map bitToSymbol).reverse ++ .mark :: older
  let R := .mark :: (bridge gap first second ++ pre.map bitToSymbol)
  have h0 := step_right machine 0 (bitToSymbol b) .blank (.running (carry 0 b)) L
    (rest.map bitToSymbol ++ R) (by cases b <;> rfl)
  have h1 := scan_right machine (carry 0 b) id (rest.map bitToSymbol) (.blank :: L) R (by
    intro s hh; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hh; cases b <;> cases a <;> rfl)
  let A := (rest.map bitToSymbol).reverse ++ .blank :: L
  have h2 := step_right machine (carry 0 b) .mark .mark (.running (carry 1 b)) A
    (bridge gap first second ++ pre.map bitToSymbol) (by cases b <;> rfl)
  have h3 := bridge_right (carry 1 b) (carry 2 b) (carry 3 b) (carry 4 b)
    gap first second (.mark :: A) (pre.map bitToSymbol)
    (by cases b <;> rfl) (by cases b <;> rfl) (by cases b <;> rfl)
    (by cases b <;> rfl) (by cases b <;> rfl) (by cases b <;> rfl)
  let B := (bridge gap first second).reverse ++ .mark :: A
  have h4 := scan_right machine (carry 4 b) id (pre.map bitToSymbol) B [] (by
    intro s hh; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hh; cases b <;> cases a <;> rfl)
  have h5 := step_left machine (carry 4 b) .blank (bitToSymbol b) (.running (carry 5 b))
    ((pre.map bitToSymbol).reverse ++ B) [] (by cases b <;> rfl)
  have h6 := scan_left machine (carry 5 b) id (pre.map bitToSymbol).reverse B [bitToSymbol b] (by
    intro s hh; obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hh); cases b <;> cases a <;> rfl)
  have h7 := bridge_left b gap first second (.mark :: A) (pre.map bitToSymbol ++ [bitToSymbol b])
  have h8 := step_fromLeft machine (carry 8 b) .mark .mark (.running (carry 9 b)) A
    (bridge gap first second ++ (pre.map bitToSymbol ++ [bitToSymbol b])) (by cases b <;> rfl)
  have h9 := scan_left machine (carry 9 b) id (rest.map bitToSymbol).reverse (.blank :: L)
    (.mark :: (bridge gap first second ++ (pre.map bitToSymbol ++ [bitToSymbol b]))) (by
      intro s hh; obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hh); cases b <;> cases a <;> rfl)
  have h10 := step_right machine (carry 9 b) .blank (bitToSymbol b) (.running 0) L
    (rest.map bitToSymbol ++ .mark :: (bridge gap first second ++ (pre.map bitToSymbol ++ [bitToSymbol b])))
    (by cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map, List.append_nil] at h1 h4 h6 h9
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (j := 1) h0 h1)
    (k := 1) h2) h3) h4) (k := 1) h5) h6) h7) (k := 1) h8) h9) (k := 1) h10
  have htime : 1 + rest.length + 1 + (gap + first + second + 3) + pre.length + 1 + pre.length +
      (gap + first + second + 3) + 1 + rest.length + 1 =
        2 * (pre.length + rest.length + gap + first + second) + 11 := by omega
  simpa only [htime, layout, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, List.append_assoc, L, R] using ht

theorem copy_to_separator (pre rest : BitString) (gap first second : Nat) (older : List Symbol) :
    steps machine ⟨.running 0, layout pre rest gap first second older⟩
      (rest.length * (2 * (pre.length + rest.length + gap + first + second) + 9)) =
      ⟨.running 0, layout (pre ++ rest) [] gap first second older⟩ := by
  induction rest generalizing pre with
  | nil => simp
  | cons b rest ih =>
    have ht := chain (copy_bit pre rest b gap first second older) (ih (pre ++ [b]))
    have htime : 2 * (pre.length + rest.length + gap + first + second) + 11 +
        rest.length * (2 * ((pre ++ [b]).length + rest.length + gap + first + second) + 9) =
        (b :: rest).length * (2 * (pre.length + (b :: rest).length + gap + first + second) + 9) := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    rw [htime] at ht
    simpa only [List.append_assoc, List.singleton_append] using ht

theorem finish_exact (input : BitString) (gap first second : Nat) (older : List Symbol) :
    steps machine ⟨.running 0, layout input [] gap first second older⟩
      (gap + first + second + 2 * input.length + 6) =
      ⟨.halted .accept, ClockWindow.inputTape input second (olderFrame input gap first older)⟩ := by
  let L := (input.map bitToSymbol).reverse ++ .mark :: older
  have h0 := step_right machine 0 .mark .mark (.running 21) L
    (bridge gap first second ++ input.map bitToSymbol) rfl
  have h1 := bridge_right 21 22 23 24 gap first second (.mark :: L) (input.map bitToSymbol)
    rfl rfl rfl rfl rfl rfl
  let B := (bridge gap first second).reverse ++ .mark :: L
  have h2 := scan_right machine 24 id (input.map bitToSymbol) B [] (by
    intro s hh; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hh; cases b <;> rfl)
  have h3 := step_left machine 24 .blank .mark (.running 25) ((input.map bitToSymbol).reverse ++ B) [] rfl
  have h4 := scan_left machine 25 id (input.map bitToSymbol).reverse B [.mark] (by
    intro s hh; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hh); cases b <;> rfl)
  have he : step machine ⟨.running 25, fromLeft B (input.map bitToSymbol ++ [.mark])⟩ =
      ⟨.halted .accept, ClockWindow.inputTape input second (olderFrame input gap first older)⟩ := by
    simp only [B, bridge, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.reverse_replicate, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map, List.append_nil] at h2 h4
  have ht := chain (chain (chain (chain (chain (j := 1) h0 h1) h2) (k := 1) h3) h4) (k := 1) he
  have htime : 1 + (gap + first + second + 3) + input.length + 1 + input.length + 1 =
      gap + first + second + 2 * input.length + 6 := by omega
  exact htime ▸ ht

def time (length gap first second : Nat) : Nat :=
  length * (2 * (length + gap + first + second) + 9) + gap + first + second + 2 * length + 6

theorem run_exact (input : BitString) (gap first second : Nat) (older : List Symbol) :
    steps machine ⟨.running machine.start, layout [] input gap first second older⟩
      (time input.length gap first second) =
      ⟨.halted .accept, ClockWindow.inputTape input second (olderFrame input gap first older)⟩ := by
  have ht := chain (copy_to_separator [] input gap first second older) (finish_exact input gap first second older)
  simpa only [time, List.length_nil, List.nil_append, Nat.zero_add, Nat.add_assoc] using ht

end PNP.TM.ClockInputCopy
