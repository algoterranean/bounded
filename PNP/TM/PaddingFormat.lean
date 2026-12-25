import PNP.TM.UnaryLength

/-! Format a retained input and a positive mark budget into the canonical
input/clock fields. One extra budget mark becomes the unary clock terminator.
All boundary marks are removed before returning to the first output bit. -/
namespace PNP.TM.PaddingFormat
open PNP.Strings SegmentScan Tape

def inputTape (word : BitString) (clock : Nat) : Tape :=
  fromRight ((word.map bitToSymbol).reverse ++ [.mark]) (List.replicate (clock + 1) .mark)

def rewind : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def format : TM 7 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, s => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, .zero, .left⟩
    | 2, .one => ⟨.running 2, .one, .left⟩
    | 2, .mark => ⟨.running 3, .mark, .right⟩
    | 3, .zero | 3, .one => ⟨.running 3, s, .right⟩
    | 3, .mark => ⟨.running 4, .one, .right⟩
    | 4, .mark => ⟨.running 4, .one, .right⟩
    | 4, .blank => ⟨.running 5, .blank, .left⟩
    | 5, .one => ⟨.running 6, .zero, .left⟩
    | 6, .zero | 6, .one => ⟨.running 6, s, .left⟩
    | 6, .mark => ⟨.halted .accept, .blank, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def prelude : TM 8 := seq rewind (UnaryLength.seed false)
def count : TM 23 := seq prelude UnaryLength.machine
def machine : TM 30 := seq count format

def output (word : BitString) (clock : Nat) : BitString :=
  PrefixCode.encodeNat word.length ++ word ++ PrefixCode.encodeNat clock

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by rw [steps_add, h, g]

theorem rewind_run (word : BitString) (clock : Nat) :
    steps rewind ⟨.running rewind.start, inputTape word clock⟩ (word.length + 2) =
      ⟨.halted .accept, fromRight [.mark] (word.map bitToSymbol ++ .mark :: List.replicate clock .mark)⟩ := by
  have h0 := step_left rewind 0 .mark .mark (.running 1) ((word.map bitToSymbol).reverse ++ [.mark])
    (List.replicate clock .mark) rfl
  have h1 := scan_left rewind 1 id (word.map bitToSymbol).reverse [.mark] (.mark :: List.replicate clock .mark) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h1
  have h2 := step_right rewind 1 .mark .mark (.halted .accept) []
    (word.map bitToSymbol ++ .mark :: List.replicate clock .mark) rfl
  have ht := chain (chain (i := 1) h0 h1) (j := 1) h2
  simpa only [inputTape, List.replicate_succ, show 1 + word.length + 1 = word.length + 2 by omega] using ht

theorem count_run (word : BitString) (clock : Nat) :
    ∃ k, k ≤ 2 * word.length * word.length + 9 * word.length + 9 ∧
      steps count ⟨.running count.start, inputTape word clock⟩ k =
        ⟨.halted .accept, RemoteRegister.cursor [] word.length
          (word.map bitToSymbol ++ .mark :: List.replicate clock .mark)⟩ := by
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs rewind (UnaryLength.seed false) _ _ _ (word.length + 2) 4 .accept
    (rewind_run word clock) (UnaryLength.seed_run false _)
  obtain ⟨b, hb, hu⟩ := UnaryLength.run word [] 0 (List.replicate clock .mark)
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at hb hu
  obtain ⟨k, hk, hv⟩ := seq_bounded_runs prelude UnaryLength.machine _ _ _ a b .accept ht hu
  refine ⟨k, ?_, hv⟩
  simp only [UnaryLength.time, Nat.mul_add, Nat.mul_zero, Nat.zero_add,
    Nat.mul_left_comm word.length 2, ← Nat.mul_assoc] at hb
  omega

theorem format_run (word : BitString) (clock : Nat) :
    steps format ⟨.running format.start, RemoteRegister.cursor [] word.length
      (word.map bitToSymbol ++ .mark :: List.replicate clock .mark)⟩ (5 * word.length + 2 * clock + 9) =
        ⟨.halted .accept, fromRight [.blank] ((output word clock).map bitToSymbol ++ [.blank])⟩ := by
  let W := word.map bitToSymbol
  let H := List.replicate word.length Symbol.one
  let P := H ++ .zero :: W
  let R := List.replicate clock Symbol.mark
  have h0 : steps format ⟨.running 0, RemoteRegister.cursor [] word.length (W ++ .mark :: R)⟩ 1 =
      ⟨.running 1, fromLeft (.mark :: (H ++ [.mark])) (W ++ .mark :: R)⟩ := by cases word <;> rfl
  have h1 := step_fromLeft format 1 .mark .zero (.running 2) (H ++ [.mark]) (W ++ .mark :: R) rfl
  have h2 := scan_left format 2 id H [.mark] (.zero :: (W ++ .mark :: R)) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, H] at h2
  have h3 := step_right format 2 .mark .mark (.running 3) [] (P ++ .mark :: R) rfl
  have h4 := scan_right format 3 id P [.mark] (.mark :: R) (by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl
    · rcases List.mem_cons.mp hs with rfl | hs
      · rfl
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id] at h4
  have h5 := step_right format 3 .mark .one (.running 4) (P.reverse ++ [.mark]) R rfl
  have h6 := scan_right format 4 (fun _ => .one) R (.one :: (P.reverse ++ [.mark])) [] (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_replicate, List.reverse_replicate, List.length_replicate, List.append_nil, R] at h6
  have h7 := step_left format 4 .blank .blank (.running 5)
    (List.replicate (clock + 1) .one ++ P.reverse ++ [.mark]) [] rfl
  have h8 := step_fromLeft format 5 .one .zero (.running 6)
    (List.replicate clock .one ++ P.reverse ++ [.mark]) [.blank] rfl
  have h9 := scan_left format 6 id (List.replicate clock .one ++ P.reverse) [.mark] [.zero, .blank] (by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl
    · have hs := List.mem_reverse.mp hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl
      · rcases List.mem_cons.mp hs with rfl | hs
        · rfl
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.reverse_append, List.reverse_reverse, List.reverse_replicate] at h9
  have h10 := step_right format 6 .mark .blank (.halted .accept) []
    (P ++ List.replicate clock .one ++ [.zero, .blank]) rfl
  have ha := chain (chain (chain (chain h0 (j := 1) h1) h2) (j := 1) (by simpa only [P, List.append_assoc, List.cons_append] using h3)) h4
  have hb := chain (chain ha (j := 1) h5) h6
  have hb' : steps format ⟨.running 0, RemoteRegister.cursor [] word.length (W ++ .mark :: R)⟩
      (1 + 1 + word.length + 1 + P.length + 1 + clock) =
      ⟨.running 4, fromRight (List.replicate (clock + 1) .one ++ P.reverse ++ [.mark]) []⟩ := by
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using hb
  have hc := chain hb' (j := 1) h7
  have hd := chain hc (j := 1) (by simpa only [List.replicate_succ, List.cons_append] using h8)
  have he := chain hd (by simpa only [List.append_assoc] using h9)
  have hf := chain he (j := 1) (by simpa only [List.append_assoc] using h10)
  simpa only [W, H, P, List.length_append, List.length_replicate, List.length_reverse, List.length_cons,
    List.length_map, output, PrefixCode.encodeNat, List.map_append, List.map_replicate, List.map_cons,
    List.map_nil, bitToSymbol, List.append_assoc, List.cons_append, List.nil_append,
    show 1 + 1 + word.length + 1 + (word.length + (word.length + 1)) + 1 + clock + 1 + 1 +
      (clock + (word.length + (word.length + 1))) + 1 = 5 * word.length + 2 * clock + 9 by omega] using hf

def time (length clock : Nat) : Nat := 2 * length * length + 14 * length + 2 * clock + 18

theorem run (word : BitString) (clock : Nat) :
    ∃ k, k ≤ time word.length clock ∧
      steps machine ⟨.running machine.start, inputTape word clock⟩ k =
        ⟨.halted .accept, fromRight [.blank] ((output word clock).map bitToSymbol ++ [.blank])⟩ := by
  obtain ⟨a, ha, ht⟩ := count_run word clock
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs count format _ _ _ a (5 * word.length + 2 * clock + 9) .accept ht (format_run word clock)
  exact ⟨k, by unfold time; omega, hu⟩

end PNP.TM.PaddingFormat
