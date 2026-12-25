import PNP.TM.RetainedStart
import PNP.TM.Encoding

/-!
# Decode a unary transition across a preserved binary master prefix

Every twelve source ones add one cell to the exterior state field. The
remainder is retained in finite control while the field is closed and the
head returns to the master's first bit. `done r` is a dispatch entry, reached
with all master bits restored; its default transition accepts in one step.
The initial exterior field must be empty. Remote clearing is composed later.
-/

namespace PNP.TM.TransitionQuotient

open PNP.Strings SegmentScan Encoding

def scan (r : Fin 12) : Fin 64 := ⟨r.val, by omega⟩
def back (r : Fin 12) : Fin 64 := ⟨16 + 3 * r.val, by omega⟩
def close (r : Fin 12) : Fin 64 := ⟨17 + 3 * r.val, by omega⟩
def home (r : Fin 12) : Fin 64 := ⟨18 + 3 * r.val, by omega⟩
def done (r : Fin 12) : Fin 64 := ⟨52 + r.val, by omega⟩

def machine : TM 64 where
  start := 0
  transition := fun q s =>
    if h : q.val < 12 then
      match s with
      | .one => if h' : q.val < 11 then ⟨.running ⟨q.val + 1, by omega⟩, .one, .right⟩
        else ⟨.running 12, .blank, .left⟩
      | .zero => ⟨.running (back ⟨q.val, h⟩), .zero, .left⟩
      | _ => ⟨.halted .reject, s, .stay⟩
    else if h' : q.val < 16 then
      match q.val, s with
      | 12, .zero | 12, .one => ⟨.running 12, s, .left⟩
      | 12, .mark => ⟨.running 13, .mark, .left⟩
      | 13, .one => ⟨.running 13, .one, .left⟩
      | 13, .blank => ⟨.running 14, .one, .right⟩
      | 14, .one => ⟨.running 14, .one, .right⟩
      | 14, .mark => ⟨.running 15, .mark, .right⟩
      | 15, .zero | 15, .one => ⟨.running 15, s, .right⟩
      | 15, .blank => ⟨.running 0, .one, .right⟩
      | _, _ => ⟨.halted .reject, s, .stay⟩
    else if h'' : q.val < 52 then
      match (q.val - 16) % 3, s with
      | 0, .zero | 0, .one => ⟨.running q, s, .left⟩
      | 0, .mark => ⟨.running ⟨q.val + 1, by omega⟩, .mark, .left⟩
      | 1, .one => ⟨.running q, .one, .left⟩
      | 1, .blank => ⟨.running ⟨q.val + 1, by omega⟩, .mark, .right⟩
      | 2, .one => ⟨.running q, .one, .right⟩
      | 2, .mark => ⟨.running (done ⟨(q.val - 16) / 3, by omega⟩), .mark, .right⟩
      | _, _ => ⟨.halted .reject, s, .stay⟩
    else ⟨.halted .accept, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem scan_one (r : Fin 12) (h : r.val < 11) :
    machine.transition (scan r) .one = ⟨.running (scan ⟨r.val + 1, by omega⟩), .one, .right⟩ := by
  simp [machine, scan, r.isLt, h]

theorem scan_zero (r : Fin 12) :
    machine.transition (scan r) .zero = ⟨.running (back r), .zero, .left⟩ := by
  simp [machine, scan, r.isLt]

private theorem back_bits (r : Fin 12) (b : Bool) :
    machine.transition (back r) (bitToSymbol b) = ⟨.running (back r), bitToSymbol b, .left⟩ := by
  have h1 : ¬16 + 3 * r.val < 12 := by omega
  have h2 : ¬16 + 3 * r.val < 16 := by omega
  have h3 : 16 + 3 * r.val < 52 := by omega
  cases b <;> simp [machine, back, h1, h2, h3, bitToSymbol]

private theorem back_mark (r : Fin 12) :
    machine.transition (back r) .mark = ⟨.running (close r), .mark, .left⟩ := by
  have h1 : ¬16 + 3 * r.val < 12 := by omega
  have h2 : ¬16 + 3 * r.val < 16 := by omega
  have h3 : 16 + 3 * r.val < 52 := by omega
  have he : 16 + 3 * r.val + 1 = 17 + 3 * r.val := by omega
  simp [machine, back, close, h1, h2, h3, he]

private theorem close_one (r : Fin 12) :
    machine.transition (close r) .one = ⟨.running (close r), .one, .left⟩ := by
  have h : (17 + 3 * r.val - 16) % 3 = 1 := by omega
  have h1 : ¬17 + 3 * r.val < 12 := by omega
  have h2 : ¬17 + 3 * r.val < 16 := by omega
  have h3 : 17 + 3 * r.val < 52 := by omega
  simp [machine, close, h, h1, h2, h3]

private theorem close_blank (r : Fin 12) :
    machine.transition (close r) .blank = ⟨.running (home r), .mark, .right⟩ := by
  have h : (17 + 3 * r.val - 16) % 3 = 1 := by omega
  have h1 : ¬17 + 3 * r.val < 12 := by omega
  have h2 : ¬17 + 3 * r.val < 16 := by omega
  have h3 : 17 + 3 * r.val < 52 := by omega
  have he : 17 + 3 * r.val + 1 = 18 + 3 * r.val := by omega
  simp [machine, close, home, h, h1, h2, h3, he]

private theorem home_one (r : Fin 12) :
    machine.transition (home r) .one = ⟨.running (home r), .one, .right⟩ := by
  have h : (18 + 3 * r.val - 16) % 3 = 2 := by omega
  have h1 : ¬18 + 3 * r.val < 12 := by omega
  have h2 : ¬18 + 3 * r.val < 16 := by omega
  have h3 : 18 + 3 * r.val < 52 := by omega
  simp [machine, home, h, h1, h2, h3]

private theorem home_mark (r : Fin 12) :
    machine.transition (home r) .mark = ⟨.running (done r), .mark, .right⟩ := by
  have h : (18 + 3 * r.val - 16) % 3 = 2 := by omega
  have hd : (18 + 3 * r.val - 16) / 3 = r.val := by omega
  have h1 : ¬18 + 3 * r.val < 12 := by omega
  have h2 : ¬18 + 3 * r.val < 16 := by omega
  have h3 : 18 + 3 * r.val < 52 := by omega
  simp [machine, home, h, hd, h1, h2, h3]

theorem done_step (r : Fin 12) (tape : Tape) :
    step machine ⟨.running (done r), tape⟩ = ⟨.halted .accept, tape⟩ := by
  have h1 : ¬52 + r.val < 12 := by omega
  have h2 : ¬52 + r.val < 16 := by omega
  have h3 : ¬52 + r.val < 52 := by omega
  simp [step, machine, done, h1, h2, h3, Tape.write, Tape.read, applyMove]

/-- The twelfth one emits a quotient cell; the master bit is restored. -/
theorem emit (before : BitString) (copied : Nat) (rest : List Symbol) :
    steps machine ⟨.running 11, RetainedStart.copyTape before copied (.one :: rest)⟩
      (2 * before.length + 2 * copied + 5) =
      ⟨.running 0, RetainedStart.copyTape (before ++ [true]) (copied + 1) rest⟩ := by
  let tail := before.map bitToSymbol ++ .blank :: rest
  have h0 := step_left machine 11 .one .blank (.running 12)
    ((before.map bitToSymbol).reverse ++ .mark :: List.replicate copied .one) rest rfl
  have h1 := scan_left machine 12 id (before.map bitToSymbol).reverse
    (.mark :: List.replicate copied .one) (.blank :: rest) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h1
  have h2 := step_fromLeft machine 12 .mark .mark (.running 13) (List.replicate copied .one) tail rfl
  have h3 := scan_left machine 13 id (List.replicate copied .one) [] (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.append_nil, List.map_id, List.reverse_replicate, List.length_replicate] at h3
  have h4 := step_right machine 13 .blank .one (.running 14) [] (List.replicate copied .one ++ .mark :: tail) rfl
  have h5 := scan_right machine 14 id (List.replicate copied .one) [.one] (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h5
  have h6 := step_right machine 14 .mark .mark (.running 15) (List.replicate copied .one ++ [.one]) tail rfl
  have h7 := scan_right machine 15 id (before.map bitToSymbol)
    (.mark :: (List.replicate copied .one ++ [.one])) (.blank :: rest) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.length_map] at h7
  have h8 := step_right machine 15 .blank .one (.running 0)
    ((before.map bitToSymbol).reverse ++ .mark :: (List.replicate copied .one ++ [.one])) rest rfl
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3)
    (k := 1) h4) h5) (k := 1) h6) h7) (k := 1) h8
  have htime : 1 + before.length + 1 + copied + 1 + copied + 1 + before.length + 1 =
      2 * before.length + 2 * copied + 5 := by omega
  rw [htime] at ht
  simpa [RetainedStart.copyTape, List.replicate_succ', List.append_assoc, bitToSymbol] using ht

/-- Scan fewer than twelve ones, remembering the residue in finite control. -/
theorem scan_residue (before : BitString) (copied count : Nat) (r : Fin 12)
    (h : r.val + count < 12) (rest : List Symbol) :
    steps machine ⟨.running (scan r), RetainedStart.copyTape before copied (List.replicate count .one ++ rest)⟩ count =
      ⟨.running (scan ⟨r.val + count, h⟩),
        RetainedStart.copyTape (before ++ List.replicate count true) copied rest⟩ := by
  induction count generalizing before r with
  | zero => simp
  | succ count ih =>
    have h0 := step_right machine (scan r) .one .one (.running (scan ⟨r.val + 1, by omega⟩))
      ((before.map bitToSymbol).reverse ++ .mark :: List.replicate copied .one)
      (List.replicate count .one ++ rest) (scan_one r (by omega))
    have ht := chain (j := 1) h0 (by
      simpa [RetainedStart.copyTape, bitToSymbol] using
        ih (before ++ [true]) ⟨r.val + 1, by omega⟩ (by change r.val + 1 + count < 12; omega))
    simpa [RetainedStart.copyTape, List.replicate_succ, List.append_assoc,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

private theorem replicate_sum (a : α) (n m : Nat) :
    List.replicate (n + m) a = List.replicate n a ++ List.replicate m a :=
  List.replicate_append_replicate.symm

theorem block (before : BitString) (copied : Nat) (rest : List Symbol) :
    steps machine ⟨.running 0, RetainedStart.copyTape before copied (List.replicate 12 .one ++ rest)⟩
      (2 * before.length + 2 * copied + 38) =
      ⟨.running 0, RetainedStart.copyTape (before ++ List.replicate 12 true) (copied + 1) rest⟩ := by
  have hs := scan_residue before copied 11 0 (by decide) (.one :: rest)
  have he := emit (before ++ List.replicate 11 true) copied rest
  have ht := chain hs he
  have htime : 11 + (2 * (before ++ List.replicate 11 true).length + 2 * copied + 5) =
      2 * before.length + 2 * copied + 38 := by simp only [List.length_append, List.length_replicate]; omega
  rw [htime] at ht
  simpa only [scan, List.append_assoc] using ht

/-- A variable number of full groups, with an exact quadratic execution count. -/
theorem blocks (before : BitString) (copied count : Nat) (rest : List Symbol) :
    steps machine ⟨.running 0, RetainedStart.copyTape before copied (List.replicate (12 * count) .one ++ rest)⟩
      (count * (2 * before.length + 2 * copied + 13 * count + 25)) =
      ⟨.running 0, RetainedStart.copyTape (before ++ List.replicate (12 * count) true) (copied + count) rest⟩ := by
  induction count generalizing before copied with
  | zero => simp
  | succ count ih =>
    have ht := chain (block before copied (List.replicate (12 * count) .one ++ rest))
      (ih (before ++ List.replicate 12 true) (copied + 1))
    have htime : 2 * before.length + 2 * copied + 38 +
        count * (2 * (before ++ List.replicate 12 true).length + 2 * (copied + 1) + 13 * count + 25) =
        (count + 1) * (2 * before.length + 2 * copied + 13 * (count + 1) + 25) := by
      simp only [List.length_append, List.length_replicate, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    rw [htime] at ht
    have hl : 12 * (count + 1) = 12 + 12 * count := by omega
    simpa only [hl, replicate_sum, List.append_assoc, Nat.add_assoc,
      Nat.add_comm 1 count] using ht

/-- Return across the unchanged master, carrying the decoded residue. -/
theorem finish (before : BitString) (copied : Nat) (r : Fin 12) (rest : List Symbol) :
    steps machine ⟨.running (scan r), RetainedStart.copyTape before copied (.zero :: rest)⟩
      (before.length + 2 * copied + 4) =
      ⟨.running (done r), fromRight (.mark :: RetainedStart.stateFrame copied)
        (before.map bitToSymbol ++ .zero :: rest)⟩ := by
  let tail := before.map bitToSymbol ++ .zero :: rest
  have h0 := step_left machine (scan r) .zero .zero (.running (back r))
    ((before.map bitToSymbol).reverse ++ .mark :: List.replicate copied .one) rest (scan_zero r)
  have h1 := scan_left machine (back r) id (before.map bitToSymbol).reverse
    (.mark :: List.replicate copied .one) (.zero :: rest) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); exact back_bits r b)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h1
  have h2 := step_fromLeft machine (back r) .mark .mark (.running (close r)) (List.replicate copied .one) tail (back_mark r)
  have h3 := scan_left machine (close r) id (List.replicate copied .one) [] (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; exact close_one r)
  simp only [List.append_nil, List.map_id, List.reverse_replicate, List.length_replicate] at h3
  have h4 := step_right machine (close r) .blank .mark (.running (home r)) []
    (List.replicate copied .one ++ .mark :: tail) (close_blank r)
  have h5 := scan_right machine (home r) id (List.replicate copied .one) [.mark] (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; exact home_one r)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h5
  have h6 := step_right machine (home r) .mark .mark (.running (done r)) (RetainedStart.stateFrame copied) tail (home_mark r)
  have ht := chain (chain (chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3)
    (k := 1) h4) h5) (k := 1) h6
  have htime : 1 + before.length + 1 + copied + 1 + copied + 1 = before.length + 2 * copied + 4 := by omega
  rw [htime] at ht
  exact ht

def time (before quotient remainder : Nat) : Nat :=
  quotient * (2 * before + 13 * quotient + 39) + before + 2 * remainder + 4

def outputTape (before : BitString) (quotient remainder : Nat) (later : List Symbol) : Tape :=
  fromRight (.mark :: RetainedStart.stateFrame quotient)
    (before.map bitToSymbol ++ List.replicate (12 * quotient + remainder) .one ++ .zero :: later)

/-- Both quotient and residue are computed from one unary field on tape. -/
theorem decode_exact (before : BitString) (quotient : Nat) (r : Fin 12) (later : List Symbol) :
    steps machine ⟨.running machine.start,
      RetainedStart.copyTape before 0 (List.replicate (12 * quotient + r.val) .one ++ .zero :: later)⟩
      (time before.length quotient r.val) = ⟨.running (done r), outputTape before quotient r.val later⟩ := by
  have hb := blocks before 0 quotient (List.replicate r.val .one ++ .zero :: later)
  simp only [Nat.zero_add] at hb
  have hr := scan_residue (before ++ List.replicate (12 * quotient) true) quotient r.val 0
    (by change 0 + r.val < 12; omega) (.zero :: later)
  simp only [Fin.val_zero, Nat.zero_add, Fin.eta] at hr
  have hf := finish ((before ++ List.replicate (12 * quotient) true) ++ List.replicate r.val true) quotient r later
  have ht := chain (chain hb hr) hf
  have htime : quotient * (2 * before.length + 2 * 0 + 13 * quotient + 25) + r.val +
      (((before ++ List.replicate (12 * quotient) true) ++ List.replicate r.val true).length + 2 * quotient + 4) =
      time before.length quotient r.val := by
    simp only [time, List.length_append, List.length_replicate, Nat.mul_zero, Nat.mul_add]
    omega
  rw [htime] at ht
  simpa only [scan, Nat.zero_add, outputTape, replicate_sum, List.map_append,
    List.map_replicate, bitToSymbol, List.append_assoc] using ht

/-- A caller that does not dispatch may instead take the default accepting exit. -/
theorem halt_exact (before : BitString) (quotient : Nat) (r : Fin 12) (later : List Symbol) :
    steps machine ⟨.running machine.start,
      RetainedStart.copyTape before 0 (List.replicate (12 * quotient + r.val) .one ++ .zero :: later)⟩
      (time before.length quotient r.val + 1) = ⟨.halted .accept, outputTape before quotient r.val later⟩ := by
  rw [steps_add, decode_exact]
  exact done_step r _

end PNP.TM.TransitionQuotient
