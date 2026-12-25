import PNP.TM.SegmentScan
import PNP.TM.Transducer
import PNP.TM.TapeEquivStep

/-! Copy a binary master past a separately marked binary certificate.
The certificate and source are restored, and the output starts after the
certificate. Later initialization can preserve both as its older frame. -/

namespace PNP.TM.CertificateCopy

open PNP.Strings SegmentScan

def sourceState (b : Bool) : Fin 14 := if b then 2 else 1
def destinationState (b : Bool) : Fin 14 := if b then 4 else 3
def returnCopyState (b : Bool) : Fin 14 := if b then 6 else 5
def returnSourceState (b : Bool) : Fin 14 := if b then 8 else 7

def acrossState (b : Bool) : Fin 14 := if b then 10 else 9
def backAcrossState (b : Bool) : Fin 14 := if b then 12 else 11

def machine : TM 14 where
  start := 0
  transition := fun q s =>
    match q.val, s with
    | 0, .zero => ⟨.running 1, .blank, .right⟩
    | 0, .one => ⟨.running 2, .blank, .right⟩
    | 0, .mark => ⟨.running 13, .mark, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .right⟩
    | 1, .mark => ⟨.running 9, .mark, .right⟩
    | 2, .mark => ⟨.running 10, .mark, .right⟩
    | 3, .zero | 3, .one => ⟨.running 3, s, .right⟩
    | 4, .zero | 4, .one => ⟨.running 4, s, .right⟩
    | 3, .blank => ⟨.running 5, .zero, .left⟩
    | 4, .blank => ⟨.running 6, .one, .left⟩
    | 5, .zero | 5, .one => ⟨.running 5, s, .left⟩
    | 6, .zero | 6, .one => ⟨.running 6, s, .left⟩
    | 5, .mark => ⟨.running 11, .mark, .left⟩
    | 6, .mark => ⟨.running 12, .mark, .left⟩
    | 7, .zero | 7, .one => ⟨.running 7, s, .left⟩
    | 8, .zero | 8, .one => ⟨.running 8, s, .left⟩
    | 7, .blank => ⟨.running 0, .zero, .right⟩
    | 8, .blank => ⟨.running 0, .one, .right⟩
    | 9, .zero | 9, .one => ⟨.running 9, s, .right⟩
    | 10, .zero | 10, .one => ⟨.running 10, s, .right⟩
    | 9, .mark => ⟨.running 3, .mark, .right⟩
    | 10, .mark => ⟨.running 4, .mark, .right⟩
    | 11, .zero | 11, .one => ⟨.running 11, s, .left⟩
    | 12, .zero | 12, .one => ⟨.running 12, s, .left⟩
    | 11, .mark => ⟨.running 7, .mark, .left⟩
    | 12, .mark => ⟨.running 8, .mark, .left⟩
    | 13, .zero | 13, .one => ⟨.running 13, s, .right⟩
    | 13, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def layout (pre rest cert : BitString) (spare : Nat) (older later : List Symbol) : Tape :=
  fromRight ((pre.map bitToSymbol).reverse ++ older)
    (rest.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark ::
      (pre.map bitToSymbol ++ List.replicate (rest.length + spare) .blank ++ later)))

def copiedTape (word cert : BitString) (spare : Nat) (older later : List Symbol) : Tape :=
  fromRight (.mark :: ((cert.map bitToSymbol).reverse ++ .mark :: ((word.map bitToSymbol).reverse ++ older)))
    (word.map bitToSymbol ++ List.replicate spare .blank ++ later)

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem scan_bits_right (q : Fin 14) (word : BitString) (left rest : List Symbol)
    (hq : ∀ b, machine.transition q (bitToSymbol b) = ⟨.running q, bitToSymbol b, .right⟩) :
    steps machine ⟨.running q, fromRight left (word.map bitToSymbol ++ rest)⟩ word.length =
      ⟨.running q, fromRight ((word.map bitToSymbol).reverse ++ left) rest⟩ := by
  simpa using scan_right machine q id (word.map bitToSymbol) left rest (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs
    exact hq b)

private theorem scan_bits_left (q : Fin 14) (word : BitString) (left rest : List Symbol)
    (hq : ∀ b, machine.transition q (bitToSymbol b) = ⟨.running q, bitToSymbol b, .left⟩) :
    steps machine ⟨.running q, fromLeft ((word.map bitToSymbol).reverse ++ left) rest⟩ word.length =
      ⟨.running q, fromLeft left (word.map bitToSymbol ++ rest)⟩ := by
  simpa using scan_left machine q id (word.map bitToSymbol).reverse left rest (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    exact hq b)

/-- Both scans of the intervening certificate are charged for every bit. -/
theorem copy_bit (pre rest cert : BitString) (b : Bool) (spare : Nat) (older later : List Symbol) :
    steps machine ⟨.running 0, layout pre (b :: rest) cert spare older later⟩
      (2 * (pre.length + rest.length + cert.length) + 7) =
        ⟨.running 0, layout (pre ++ [b]) rest cert spare older later⟩ := by
  let L := (pre.map bitToSymbol).reverse ++ older
  let T := List.replicate (rest.length + spare) Symbol.blank ++ later
  let S := (rest.map bitToSymbol).reverse ++ .blank :: L
  let C := (cert.map bitToSymbol).reverse ++ .mark :: S
  have h0 := step_right machine 0 (bitToSymbol b) .blank (.running (sourceState b)) L
    (rest.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: (pre.map bitToSymbol ++ .blank :: T)))
    (by cases b <;> rfl)
  have h1 := scan_bits_right (sourceState b) rest (.blank :: L)
    (.mark :: (cert.map bitToSymbol ++ .mark :: (pre.map bitToSymbol ++ .blank :: T))) (by intro a; cases b <;> cases a <;> rfl)
  have h2 := step_right machine (sourceState b) .mark .mark (.running (acrossState b)) S
    (cert.map bitToSymbol ++ .mark :: (pre.map bitToSymbol ++ .blank :: T)) (by cases b <;> rfl)
  have h3 := scan_bits_right (acrossState b) cert (.mark :: S)
    (.mark :: (pre.map bitToSymbol ++ .blank :: T)) (by intro a; cases b <;> cases a <;> rfl)
  have h4 := step_right machine (acrossState b) .mark .mark (.running (destinationState b)) C
    (pre.map bitToSymbol ++ .blank :: T) (by cases b <;> rfl)
  have h5 := scan_bits_right (destinationState b) pre (.mark :: C) (.blank :: T)
    (by intro a; cases b <;> cases a <;> rfl)
  have h6 := step_left machine (destinationState b) .blank (bitToSymbol b) (.running (returnCopyState b))
    ((pre.map bitToSymbol).reverse ++ .mark :: C) T (by cases b <;> rfl)
  have h7 := scan_bits_left (returnCopyState b) pre (.mark :: C) (bitToSymbol b :: T)
    (by intro a; cases b <;> cases a <;> rfl)
  have h8 := step_fromLeft machine (returnCopyState b) .mark .mark (.running (backAcrossState b)) C
    (pre.map bitToSymbol ++ bitToSymbol b :: T) (by cases b <;> rfl)
  have h9 := scan_bits_left (backAcrossState b) cert (.mark :: S)
    (.mark :: (pre.map bitToSymbol ++ bitToSymbol b :: T)) (by intro a; cases b <;> cases a <;> rfl)
  have h10 := step_fromLeft machine (backAcrossState b) .mark .mark (.running (returnSourceState b)) S
    (cert.map bitToSymbol ++ .mark :: (pre.map bitToSymbol ++ bitToSymbol b :: T)) (by cases b <;> rfl)
  have h11 := scan_bits_left (returnSourceState b) rest (.blank :: L)
    (.mark :: (cert.map bitToSymbol ++ .mark :: (pre.map bitToSymbol ++ bitToSymbol b :: T)))
    (by intro a; cases b <;> cases a <;> rfl)
  have h12 := step_right machine (returnSourceState b) .blank (bitToSymbol b) (.running 0) L
    (rest.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: (pre.map bitToSymbol ++ bitToSymbol b :: T)))
    (by cases b <;> rfl)
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (chain (j := 1)
    h0 h1) (k := 1) h2) h3) (k := 1) h4) h5) (k := 1) h6) h7) (k := 1) h8) h9) (k := 1) h10) h11) (k := 1) h12
  have htime : 1 + rest.length + 1 + cert.length + 1 + pre.length + 1 + pre.length + 1 + cert.length + 1 + rest.length + 1 =
      2 * (pre.length + rest.length + cert.length) + 7 := by omega
  rw [htime] at ht
  simpa [layout, L, S, C, T, List.length_cons, Nat.add_right_comm, List.replicate_succ,
    List.map_append, List.reverse_append, List.append_assoc] using ht

theorem copy_to_separator (pre rest cert : BitString) (spare : Nat) (older later : List Symbol) :
    steps machine ⟨.running 0, layout pre rest cert spare older later⟩
      (rest.length * (2 * (pre.length + rest.length + cert.length) + 5)) =
        ⟨.running 0, layout (pre ++ rest) [] cert spare older later⟩ := by
  induction rest generalizing pre with
  | nil => simp [layout]
  | cons b rest ih =>
    have ht := chain (copy_bit pre rest cert b spare older later) (ih (pre ++ [b]))
    have htime : 2 * (pre.length + rest.length + cert.length) + 7 +
        rest.length * (2 * ((pre ++ [b]).length + rest.length + cert.length) + 5) =
        (b :: rest).length * (2 * (pre.length + (b :: rest).length + cert.length) + 5) := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [htime] at ht
    simpa [List.append_assoc] using ht

def time (length certLength : Nat) : Nat := length * (2 * (length + certLength) + 5) + certLength + 2

theorem copy_exact (word cert : BitString) (spare : Nat) (older later : List Symbol) :
    steps machine ⟨.running machine.start, layout [] word cert spare older later⟩ (time word.length cert.length) =
      ⟨.halted .accept, copiedTape word cert spare older later⟩ := by
  have ht := copy_to_separator [] word cert spare older later
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at ht
  have h0 := step_right machine 0 .mark .mark (.running 13) ((word.map bitToSymbol).reverse ++ older)
    (cert.map bitToSymbol ++ .mark :: (word.map bitToSymbol ++ List.replicate spare .blank ++ later)) rfl
  have h1 := scan_bits_right 13 cert (.mark :: ((word.map bitToSymbol).reverse ++ older))
    (.mark :: (word.map bitToSymbol ++ List.replicate spare .blank ++ later)) (by intro b; cases b <;> rfl)
  have h2 := step_right machine 13 .mark .mark (.halted .accept)
    ((cert.map bitToSymbol).reverse ++ .mark :: ((word.map bitToSymbol).reverse ++ older))
    (word.map bitToSymbol ++ List.replicate spare .blank ++ later) rfl
  have hf := chain (chain (j := 1) h0 h1) (k := 1) h2
  have hf' : steps machine ⟨.running 0, layout word [] cert spare older later⟩ (cert.length + 2) =
      ⟨.halted .accept, copiedTape word cert spare older later⟩ := by
    simpa only [layout, copiedTape, List.map_nil, List.nil_append, List.length_nil, Nat.zero_add,
      show 1 + cert.length + 1 = cert.length + 2 by omega] using hf
  simpa only [time, Nat.add_assoc] using chain ht hf'

end PNP.TM.CertificateCopy
