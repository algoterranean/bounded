import PNP.TM.FixedFrameScan
import PNP.TM.Encoding

/-! Move one blank left across a fixed number of marked fields. Every
crossed cell shifts right by one; all exterior cells remain unchanged.
Only the number of fields is represented in finite control. -/
namespace PNP.TM.FieldHoleShift
open SegmentScan

def seek (q : Fin (count + 1)) : Fin (6 * (count + 1)) := ⟨6 * q.val, by omega⟩
def read (q : Fin (count + 1)) : Fin (6 * (count + 1)) := ⟨6 * q.val + 1, by omega⟩
def carry (q : Fin (count + 1)) (s : Symbol) : Fin (6 * (count + 1)) :=
  ⟨6 * q.val + 2 + Encoding.encodeSymbol s, by have := Encoding.encodeSymbol_lt s; omega⟩
def next (q : Fin (count + 1)) (s : Symbol) : Fin (count + 1) :=
  ⟨if s = .mark then q.val - 1 else q.val, by split <;> omega⟩

def machine (count : Nat) : TM (6 * (count + 1)) where
  start := seek ⟨count, by omega⟩
  transition := fun q s =>
    let field : Fin (count + 1) := ⟨q.val / 6, by omega⟩
    if q.val % 6 = 0 then
      if s = .blank then
        if field.val = 0 then ⟨.halted .accept, s, .right⟩ else ⟨.running (read field), s, .left⟩
      else ⟨.halted .reject, s, .stay⟩
    else if q.val % 6 = 1 then ⟨.running (carry (next field s) s), .blank, .right⟩
    else if s = .blank then
      ⟨.running (seek field), (Encoding.decodeSymbol (q.val % 6 - 2)).getD .blank, .left⟩
    else ⟨.halted .reject, s, .stay⟩

def word : List (List Symbol) → List Symbol
  | [] => []
  | field :: fields => field ++ .mark :: word fields

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem seek_transition (q : Fin (count + 1)) (hp : 0 < q.val) :
    (machine count).transition (seek q) .blank = ⟨.running (read q), .blank, .left⟩ := by
  have hd : 6 * q.val / 6 = q.val := by omega
  simp [machine, seek, hd, show ¬ 6 * q.val < 6 by omega]

theorem read_transition (q : Fin (count + 1)) (s : Symbol) :
    (machine count).transition (read q) s = ⟨.running (carry (next q s) s), .blank, .right⟩ := by
  have hd : (6 * q.val + 1) / 6 = q.val := by omega
  simp [machine, read, hd]

theorem carry_transition (q : Fin (count + 1)) (s : Symbol) :
    (machine count).transition (carry q s) .blank = ⟨.running (seek q), s, .left⟩ := by
  have hs := Encoding.encodeSymbol_lt s
  have hd : (6 * q.val + 2 + Encoding.encodeSymbol s) / 6 = q.val := by omega
  have hm : (6 * q.val + 2 + Encoding.encodeSymbol s) % 6 = 2 + Encoding.encodeSymbol s := by omega
  simp only [machine, carry, hd, hm, show ¬ 2 + Encoding.encodeSymbol s = 0 by omega,
    show ¬ 2 + Encoding.encodeSymbol s = 1 by omega, ↓reduceIte, Fin.eta]
  cases s <;> rfl

theorem swap (q : Fin (count + 1)) (s : Symbol) (older later : List Symbol) (hp : 0 < q.val) :
    steps (machine count) ⟨.running (seek q), fromRight (s :: older) (.blank :: later)⟩ 3 =
      ⟨.running (seek (next q s)), fromRight older (.blank :: s :: later)⟩ := by
  have h0 := step_left (machine count) (seek q) .blank .blank (.running (read q)) (s :: older) later (seek_transition q hp)
  have h1 := step_right (machine count) (read q) s .blank (.running (carry (next q s) s)) older (.blank :: later) (read_transition q s)
  have h2 := step_left (machine count) (carry (next q s) s) .blank s (.running (seek (next q s))) (.blank :: older) later
    (carry_transition (next q s) s)
  exact chain (chain (i := 1) h0 (j := 1) h1) (j := 1) h2

theorem field_run (q : Fin (count + 1)) (field older later : List Symbol) (hp : 0 < q.val)
    (hc : ∀ s ∈ field, s ≠ .mark) :
    steps (machine count) ⟨.running (seek q), fromRight (field ++ older) (.blank :: later)⟩ (3 * field.length) =
      ⟨.running (seek q), fromRight older (.blank :: (field.reverse ++ later))⟩ := by
  induction field generalizing later with
  | nil => rfl
  | cons s field ih =>
    have h0 := swap q s (field ++ older) later hp
    have hn : next q s = q := by simp [next, hc s (List.mem_cons_self ..)]
    rw [hn] at h0
    have h1 := ih (s :: later) (by intro t ht; exact hc t (List.mem_cons_of_mem s ht))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      show 3 + 3 * field.length = 3 * (field.length + 1) by omega] using chain h0 h1

theorem fields_run (fields : List (List Symbol)) (older later : List Symbol)
    (hlen : fields.length ≤ count) (hc : FixedFrameScan.Clean fields) :
    steps (machine count) ⟨.running (seek ⟨fields.length, by omega⟩), fromRight (word fields ++ older) (.blank :: later)⟩
      (3 * (word fields).length) =
      ⟨.running (seek ⟨0, by omega⟩), fromRight older (.blank :: ((word fields).reverse ++ later))⟩ := by
  induction fields generalizing later with
  | nil => rfl
  | cons field fields ih =>
    have hlen' : fields.length ≤ count := by simp only [List.length_cons] at hlen; omega
    have h0 := field_run (count := count) ⟨(field :: fields).length, by omega⟩ field (.mark :: (word fields ++ older)) later
      (by simp) (fun s hs => hc field (List.mem_cons_self ..) s hs)
    have h1 := swap (count := count) ⟨(field :: fields).length, by omega⟩ .mark (word fields ++ older) (field.reverse ++ later) (by simp)
    have hn : next (count := count) ⟨(field :: fields).length, by omega⟩ .mark = ⟨fields.length, by omega⟩ := by simp [next]
    rw [hn] at h1
    have h2 := ih (.mark :: (field.reverse ++ later)) hlen' (fun f hf => hc f (List.mem_cons_of_mem field hf))
    simpa [word, List.append_assoc, List.reverse_append, List.reverse_cons,
      Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using chain (chain h0 h1) h2

theorem run (fields : List (List Symbol)) (older later : List Symbol)
    (hlen : fields.length = count) (hc : FixedFrameScan.Clean fields) :
    steps (machine count) ⟨.running (machine count).start, fromRight (word fields ++ older) (.blank :: later)⟩
      (3 * (word fields).length + 1) =
      ⟨.halted .accept, fromRight (.blank :: older) ((word fields).reverse ++ later)⟩ := by
  have h0 := fields_run (count := count) fields older later (by omega) hc
  have h1 := step_right (machine count) (seek ⟨0, by omega⟩) .blank .blank (.halted .accept) older
    ((word fields).reverse ++ later) (by simp [machine, seek])
  simpa only [hlen] using chain h0 (j := 1) h1

end PNP.TM.FieldHoleShift
