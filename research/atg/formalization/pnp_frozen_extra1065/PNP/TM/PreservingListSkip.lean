import PNP.TM.SegmentScan
import PNP.PrefixCode

/-! Skip a counted list of unary fields in place. The header supplies its
own temporary counter; all input bits are restored before accepting at the
next field. No scratch space or length parameter is supplied to the TM. -/

namespace PNP.TM.PreservingListSkip

open PNP.Strings SegmentScan

def machine : TM 9 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero => ⟨.halted .accept, .zero, .right⟩
    | 0, .one => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .zero => ⟨.running 2, .mark, .right⟩
    | 2, .one => ⟨.running 2, .one, .right⟩
    | 2, .zero => ⟨.running 3, .blank, .left⟩
    | 3, .one | 3, .zero => ⟨.running 3, s, .left⟩
    | 3, .mark => ⟨.running 4, .mark, .left⟩
    | 4, .zero => ⟨.running 4, .zero, .left⟩
    | 4, .one => ⟨.running 5, .zero, .right⟩
    | 4, .mark => ⟨.running 7, .one, .right⟩
    | 5, .zero => ⟨.running 5, .zero, .right⟩
    | 5, .mark => ⟨.running 6, .mark, .right⟩
    | 6, .one | 6, .zero => ⟨.running 6, s, .right⟩
    | 6, .blank => ⟨.running 2, .zero, .right⟩
    | 7, .zero => ⟨.running 7, .one, .right⟩
    | 7, .mark => ⟨.running 8, .zero, .right⟩
    | 8, .one | 8, .zero => ⟨.running 8, s, .right⟩
    | 8, .blank => ⟨.halted .accept, .zero, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def layout (used remaining : Nat) (before : BitString) (older rest : List Symbol) : Tape :=
  fromLeft (List.replicate used .zero ++ List.replicate remaining .one ++ .mark :: older)
    (.mark :: (before.map bitToSymbol ++ .blank :: rest))

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem replicate_cons (count : Nat) (s : Symbol) (tail : List Symbol) :
    List.replicate count s ++ s :: tail = s :: (List.replicate count s ++ tail) := by
  calc
    _ = (List.replicate count s ++ [s]) ++ tail := by simp
    _ = List.replicate (count + 1) s ++ tail := by rw [← List.replicate_succ']
    _ = _ := by rw [List.replicate_succ]; rfl

private theorem bits_left (before : BitString) (older rest : List Symbol) :
    steps machine ⟨.running 3, fromLeft ((before.map bitToSymbol).reverse ++ older) rest⟩ before.length =
      ⟨.running 3, fromLeft older (before.map bitToSymbol ++ rest)⟩ := by
  simpa using scan_left machine 3 id (before.map bitToSymbol).reverse older rest (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)

private theorem bits_right (q : Fin 9) (hq : q = 6 ∨ q = 8) (before : BitString) (older rest : List Symbol) :
    steps machine ⟨.running q, fromRight older (before.map bitToSymbol ++ rest)⟩ before.length =
      ⟨.running q, fromRight ((before.map bitToSymbol).reverse ++ older) rest⟩ := by
  simpa using scan_right machine q id (before.map bitToSymbol) older rest (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; rcases hq with rfl | rfl <;> cases b <;> rfl)

theorem skip_one (used remaining value : Nat) (before : BitString) (older rest : List Symbol) :
    steps machine ⟨.running 4, layout used (remaining + 1) before older
      (List.replicate value .one ++ .zero :: rest)⟩ (2 * used + 2 * before.length + 2 * value + 6) =
      ⟨.running 4, layout (used + 1) remaining (before ++ false :: List.replicate value true) older rest⟩ := by
  let T := .mark :: (before.map bitToSymbol ++ .blank :: (List.replicate value Symbol.one ++ .zero :: rest))
  let O := List.replicate remaining Symbol.one ++ .mark :: older
  let U := List.replicate used Symbol.zero
  let P := before ++ false :: List.replicate value true
  have h0 := scan_left machine 4 id U (.one :: O) T (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, U] at h0
  have h1 := step_right machine 4 .one .zero (.running 5) O (U ++ T) rfl
  have h2 := scan_right machine 5 id U (.zero :: O) T (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, U] at h2
  have h3 := step_right machine 5 .mark .mark (.running 6) (U ++ .zero :: O)
    (before.map bitToSymbol ++ .blank :: (List.replicate value .one ++ .zero :: rest)) rfl
  have h4 := bits_right 6 (Or.inl rfl) before (.mark :: (U ++ .zero :: O))
    (.blank :: (List.replicate value .one ++ .zero :: rest))
  have h5 := step_right machine 6 .blank .zero (.running 2)
    ((before.map bitToSymbol).reverse ++ .mark :: (U ++ .zero :: O)) (List.replicate value .one ++ .zero :: rest) rfl
  have h6 := scan_right machine 2 id (List.replicate value .one)
    (.zero :: ((before.map bitToSymbol).reverse ++ .mark :: (U ++ .zero :: O))) (.zero :: rest) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate] at h6
  have hp : (P.map bitToSymbol).reverse = List.replicate value .one ++ .zero :: (before.map bitToSymbol).reverse := by
    simp [P, bitToSymbol, List.reverse_append, List.reverse_cons, List.append_assoc]
  have h7 := step_left machine 2 .zero .blank (.running 3)
    ((P.map bitToSymbol).reverse ++ .mark :: (U ++ .zero :: O)) rest rfl
  have h8 := bits_left P (.mark :: (U ++ .zero :: O)) (.blank :: rest)
  have h9 := step_fromLeft machine 3 .mark .mark (.running 4) (U ++ .zero :: O)
    (P.map bitToSymbol ++ .blank :: rest) rfl
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (chain h0 (k := 1) h1) h2)
    (k := 1) h3) h4) (k := 1) h5) h6) (k := 1) (by simpa only [hp, List.append_assoc, List.cons_append] using h7)) h8) (k := 1) h9
  simpa [layout, P, T, O, U, List.replicate_succ, List.append_assoc,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.two_mul, replicate_cons] using ht

theorem finish (used : Nat) (before : BitString) (older rest : List Symbol) :
    steps machine ⟨.running 4, layout used 0 before older rest⟩ (2 * used + before.length + 3) =
      ⟨.halted .accept, fromRight
        ((before.map bitToSymbol ++ [Symbol.zero]).reverse ++ .zero :: (List.replicate (used + 1) .one ++ older)) rest⟩ := by
  let T := .mark :: (before.map bitToSymbol ++ .blank :: rest)
  have h0 := scan_left machine 4 id (List.replicate used .zero) (.mark :: older) T (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate] at h0
  have h1 := step_right machine 4 .mark .one (.running 7) older (List.replicate used .zero ++ T) rfl
  have h2 := scan_right machine 7 (fun _ => .one) (List.replicate used .zero) (.one :: older) T (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_replicate, List.reverse_replicate] at h2
  have h3 := step_right machine 7 .mark .zero (.running 8) (List.replicate used .one ++ .one :: older)
    (before.map bitToSymbol ++ .blank :: rest) rfl
  have h4 := bits_right 8 (Or.inr rfl) before (.zero :: (List.replicate used .one ++ .one :: older)) (.blank :: rest)
  have h5 := step_right machine 8 .blank .zero (.halted .accept)
    ((before.map bitToSymbol).reverse ++ .zero :: (List.replicate used .one ++ .one :: older)) rest rfl
  simpa [layout, T, List.replicate_succ', List.reverse_append, List.append_assoc,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.two_mul] using
    chain (chain (chain (chain (chain h0 (k := 1) h1) h2) (k := 1) h3) h4) (k := 1) h5

def trail : List Nat → BitString
  | [] => []
  | value :: values => false :: (List.replicate value true ++ trail values)

theorem trail_length (values : List Nat) :
    (trail values).length = (PrefixCode.encodeItems PrefixCode.nat values).length := by
  induction values with
  | nil => rfl
  | cons value values ih => simp [trail, PrefixCode.encodeItems, PrefixCode.nat, PrefixCode.encodeNat, ih]; omega

theorem trail_fields (values : List Nat) :
    trail values ++ [false] = false :: PrefixCode.encodeItems PrefixCode.nat values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp [trail, PrefixCode.encodeItems, PrefixCode.nat, PrefixCode.encodeNat, List.append_assoc, ih]

theorem loop_run (used : Nat) (values : List Nat) (before : BitString) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * (values.length + 1) *
      (used + values.length + before.length + (trail values).length + 3) ∧
      steps machine ⟨.running 4, layout used values.length before older
        ((PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ rest)⟩ k =
        ⟨.halted .accept, fromRight
          (((before ++ trail values).map bitToSymbol ++ [Symbol.zero]).reverse ++
            .zero :: (List.replicate (used + values.length + 1) .one ++ older)) rest⟩ := by
  induction values generalizing used before with
  | nil =>
    refine ⟨2 * used + before.length + 3, by simp; omega, ?_⟩
    simpa [trail, PrefixCode.encodeItems] using finish used before older rest
  | cons value values ih =>
    obtain ⟨j, hj, ht⟩ := ih (used + 1) (before ++ false :: List.replicate value true)
    have hs := skip_one used values.length value before older
      ((PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ rest)
    refine ⟨2 * used + 2 * before.length + 2 * value + 6 + j, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_replicate] at hj
      simp only [trail, List.length_cons, List.length_append, List.length_replicate, Nat.add_mul, Nat.mul_add, Nat.mul_one] at hj ⊢
      omega
    · have h := chain hs ht
      simpa [trail, PrefixCode.encodeItems, PrefixCode.nat, PrefixCode.encodeNat, bitToSymbol,
        List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem enter (count value : Nat) (older rest : List Symbol) :
    steps machine ⟨.running 0, fromRight older (List.replicate (count + 1) .one ++
      .zero :: (List.replicate value .one ++ .zero :: rest))⟩ (count + 2 * value + 4) =
      ⟨.running 4, layout 0 count (List.replicate value true) older rest⟩ := by
  have h0 := step_right machine 0 .one .mark (.running 1) older
    (List.replicate count .one ++ .zero :: (List.replicate value .one ++ .zero :: rest)) rfl
  have h1 := scan_right machine 1 id (List.replicate count .one) (.mark :: older)
    (.zero :: (List.replicate value .one ++ .zero :: rest)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate] at h1
  have h2 := step_right machine 1 .zero .mark (.running 2) (List.replicate count .one ++ .mark :: older)
    (List.replicate value .one ++ .zero :: rest) rfl
  have h3 := scan_right machine 2 id (List.replicate value .one)
    (.mark :: (List.replicate count .one ++ .mark :: older)) (.zero :: rest) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate] at h3
  have h4 := step_left machine 2 .zero .blank (.running 3)
    (List.replicate value .one ++ .mark :: (List.replicate count .one ++ .mark :: older)) rest rfl
  have h5 := bits_left (List.replicate value true) (.mark :: (List.replicate count .one ++ .mark :: older)) (.blank :: rest)
  simp only [List.map_replicate, bitToSymbol, List.reverse_replicate] at h5
  have h6 := step_fromLeft machine 3 .mark .mark (.running 4) (List.replicate count .one ++ .mark :: older)
    (List.replicate value .one ++ .blank :: rest) rfl
  simpa [layout, List.replicate_succ, bitToSymbol, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.two_mul] using
    chain (chain (chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3) (k := 1) h4) h5) (k := 1) h6

/-- All temporary marks, zeros, and blanks are restored. The arbitrary
    following symbols are not read before this successful exit. -/
theorem run (values : List Nat) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * (PrefixCode.nat.list.encode values).length * (PrefixCode.nat.list.encode values).length ∧
      steps machine ⟨.running machine.start,
        fromRight older ((PrefixCode.nat.list.encode values).map bitToSymbol ++ rest)⟩ k =
        ⟨.halted .accept, fromRight (((PrefixCode.nat.list.encode values).map bitToSymbol).reverse ++ older) rest⟩ := by
  cases values with
  | nil => exact ⟨1, by decide, rfl⟩
  | cons value values =>
    obtain ⟨j, hj, ht⟩ := loop_run 0 values (List.replicate value true) older rest
    have hs := enter values.length value older
      ((PrefixCode.encodeItems PrefixCode.nat values).map bitToSymbol ++ rest)
    have he : (List.replicate value true ++ trail values).map bitToSymbol ++ [Symbol.zero] =
        (PrefixCode.encodeItems PrefixCode.nat (value :: values)).map bitToSymbol := by
      rw [show [Symbol.zero] = [false].map bitToSymbol by rfl, ← List.map_append,
        List.append_assoc, trail_fields]
      simp [PrefixCode.encodeItems, PrefixCode.nat, PrefixCode.encodeNat, List.append_assoc]
    rw [he] at ht
    refine ⟨values.length + 2 * value + 4 + j, ?_, ?_⟩
    · let N := (PrefixCode.nat.list.encode (value :: values)).length
      have hN : N = values.length + value + (trail values).length + 3 := by
        simp [N, PrefixCode.list, PrefixCode.nat, PrefixCode.encodeNat, PrefixCode.encodeItems, trail_length]
        omega
      have hpre : values.length + 2 * value + 4 ≤ 2 * N := by omega
      have hj' : j ≤ 2 * (values.length + 1) * N := by
        simpa only [hN, Nat.zero_add, List.length_replicate] using hj
      have hb := Nat.mul_le_mul_right N (show 2 * (values.length + 2) ≤ 2 * N by omega)
      change _ ≤ 2 * N * N
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at hj' hb
      omega
    · have h := chain hs ht
      simpa [PrefixCode.list, PrefixCode.nat, PrefixCode.encodeNat, PrefixCode.encodeItems,
        bitToSymbol, List.reverse_append, List.reverse_cons, List.append_assoc] using h

end PNP.TM.PreservingListSkip
