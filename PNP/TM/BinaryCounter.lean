import PNP.TM.SegmentScan

/-! A four-state bounded binary counter. The head starts and finishes on
the left mark of `mark | little-endian bits | mark`. Both exterior tape
frames are preserved. Acceptance reports a successor; rejection reports
overflow, after replacing all counter bits by zero. -/
namespace PNP.TM.BinaryCounter

open SegmentScan

def value : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * value bs

def bits (a : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => (a % 2 == 1) :: bits (a / 2) n

@[simp] theorem bits_length (a n : Nat) : (bits a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [bits, ih]

theorem bits_zero (n : Nat) : bits 0 n = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits, ih, List.replicate_succ]

theorem bits_append (a n k : Nat) : bits a (n + k) = bits a n ++ bits (a / 2 ^ n) k := by
  induction n generalizing a with
  | zero => simp [bits]
  | succ n ih =>
      rw [show n + 1 + k = (n + k) + 1 by omega]
      simp only [bits, ih, List.cons_append, Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem bits_getElem? (a n i : Nat) (hi : i < n) :
    (bits a n)[i]? = some (a / 2 ^ i % 2 == 1) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => simp [bits]
      | succ i =>
          simpa only [bits, List.getElem?_cons_succ, Nat.pow_succ', Nat.div_div_eq_div_mul] using
            ih (a / 2) i (by omega)

theorem value_lt (bs : List Bool) : value bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [value, Nat.pow_succ] <;> omega

theorem bits_value (bs : List Bool) : bits (value bs) bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [bits, value, Nat.add_mul_div_left, ih]

theorem value_bits {a n : Nat} (ha : a < 2 ^ n) : value (bits a n) = a := by
  induction n generalizing a with
  | zero =>
      have : a = 0 := by simpa using ha
      subst a
      rfl
  | succ n ih =>
      have hd : a / 2 < 2 ^ n := by
        have hp := Nat.mod_add_div a 2
        rw [Nat.pow_succ] at ha
        omega
      simp only [bits, value, ih hd]
      have hm : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hp := Nat.mod_add_div a 2
      rcases hm with hm | hm <;> simp [hm] <;> omega

theorem value_injective {xs ys : List Bool} (hl : xs.length = ys.length)
    (hv : value xs = value ys) : xs = ys := by
  rw [← bits_value xs, ← bits_value ys, hl, hv]

def next : List Bool → List Bool
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: next bs

def overflow : List Bool → Bool
  | [] => true
  | false :: _ => false
  | true :: bs => overflow bs

def carryLength : List Bool → Nat
  | [] => 0
  | false :: _ => 0
  | true :: bs => carryLength bs + 1

@[simp] theorem next_length (bs : List Bool) : (next bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [next, ih]

theorem carryLength_le (bs : List Bool) : carryLength bs ≤ bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih => cases b <;> simp [carryLength] <;> omega

theorem next_value (bs : List Bool) :
    value (next bs) + (if overflow bs then 2 ^ bs.length else 0) = value bs + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => simp [next, overflow, value, Nat.add_comm]
      | true =>
          cases h : overflow bs <;>
            simp only [next, overflow, value, List.length_cons, Nat.pow_succ, h,
              Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at * <;> omega

theorem overflow_iff (bs : List Bool) : overflow bs = true ↔ value bs + 1 = 2 ^ bs.length := by
  have hn := next_value bs
  have hv := value_lt bs
  have hv' := value_lt (next bs)
  rw [next_length] at hv'
  cases h : overflow bs <;> simp only [h, ↓reduceIte] at hn ⊢ <;> simp_all <;> omega

theorem next_value_of_lt (bs : List Bool) (h : value bs + 1 < 2 ^ bs.length) :
    overflow bs = false ∧ value (next bs) = value bs + 1 := by
  have hn := next_value bs
  cases ho : overflow bs
  · exact ⟨rfl, by simpa [ho] using hn⟩
  · have := (overflow_iff bs).mp ho; omega

def machine : TM 4 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .zero, .right⟩
    | 1, .zero => ⟨.running 2, .one, .left⟩
    | 1, .mark => ⟨.running 3, .mark, .left⟩
    | 2, .zero | 2, .one => ⟨.running 2, s, .left⟩
    | 3, .zero | 3, .one => ⟨.running 3, s, .left⟩
    | 2, .mark => ⟨.halted .accept, .mark, .stay⟩
    | 3, .mark => ⟨.halted .reject, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def layout (bs : List Bool) (older tail : List Symbol) : Tape :=
  fromRight older (.mark :: (bs.map bitToSymbol ++ .mark :: tail))

def outcome (bs : List Bool) : HaltState := if overflow bs then .reject else .accept
def returnState (bs : List Bool) : Fin 4 := if overflow bs then 3 else 2

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem carry (bs : List Bool) (left tail : List Symbol) :
    steps machine ⟨.running 1, fromRight left (bs.map bitToSymbol ++ .mark :: tail)⟩
      (2 * carryLength bs + 1) =
      ⟨.running (returnState bs), fromLeft left ((next bs).map bitToSymbol ++ .mark :: tail)⟩ := by
  induction bs generalizing left with
  | nil => exact step_left machine 1 .mark .mark (.running 3) left tail rfl
  | cons b bs ih =>
      cases b with
      | false =>
          exact step_left machine 1 .zero .one (.running 2) left
            (bs.map bitToSymbol ++ .mark :: tail) rfl
      | true =>
          have h0 := step_right machine 1 .one .zero (.running 1) left
            (bs.map bitToSymbol ++ .mark :: tail) rfl
          have h1 := ih (.zero :: left)
          have h2 := step_fromLeft machine (returnState bs) .zero .zero
            (.running (returnState bs)) left ((next bs).map bitToSymbol ++ .mark :: tail)
            (by unfold returnState; split <;> rfl)
          have h := chain (chain (j := 1) h0 h1) (k := 1) h2
          rw [show 1 + (2 * carryLength bs + 1) + 1 =
            2 * (carryLength bs + 1) + 1 by omega] at h
          exact h

/-- Exact transitions, including both boundary marks. No counter length or
value is stored in the machine's finite control. -/
theorem run_exact (bs : List Bool) (older tail : List Symbol) :
    steps machine ⟨.running machine.start, layout bs older tail⟩ (2 * carryLength bs + 3) =
      ⟨.halted (outcome bs), layout (next bs) older tail⟩ := by
  have h0 := step_right machine 0 .mark .mark (.running 1) older
    (bs.map bitToSymbol ++ .mark :: tail) rfl
  have h1 := carry bs (.mark :: older) tail
  have h2 : steps machine
      ⟨.running (returnState bs), fromLeft (.mark :: older) ((next bs).map bitToSymbol ++ .mark :: tail)⟩ 1 =
      ⟨.halted (outcome bs), layout (next bs) older tail⟩ := by
    unfold returnState outcome
    split <;> rfl
  have h := chain (chain (j := 1) h0 h1) h2
  rwa [show 1 + (2 * carryLength bs + 1) + 1 = 2 * carryLength bs + 3 by omega] at h

theorem successor {a n : Nat} (ha : a + 1 < 2 ^ n) (older tail : List Symbol) :
    ∃ t, t ≤ 2 * n + 3 ∧
      steps machine ⟨.running machine.start, layout (bits a n) older tail⟩ t =
        ⟨.halted .accept, layout (bits (a + 1) n) older tail⟩ := by
  have hv := value_bits (show a < 2 ^ n by omega)
  have hn := next_value_of_lt (bits a n) (by simpa [hv] using ha)
  have he : next (bits a n) = bits (a + 1) n :=
    value_injective (by simp) (by rw [hn.2, hv, value_bits ha])
  refine ⟨2 * carryLength (bits a n) + 3, ?_, ?_⟩
  · have := carryLength_le (bits a n); simp only [bits_length] at this; omega
  · simpa [outcome, hn.1, he] using run_exact (bits a n) older tail

theorem exhausted {a n : Nat} (ha : a + 1 = 2 ^ n) (older tail : List Symbol) :
    ∃ t, t ≤ 2 * n + 3 ∧
      steps machine ⟨.running machine.start, layout (bits a n) older tail⟩ t =
        ⟨.halted .reject, layout (bits 0 n) older tail⟩ := by
  have hv := value_bits (show a < 2 ^ n by omega)
  have ho := (overflow_iff (bits a n)).mpr (by simpa [hv] using ha)
  have hn := next_value (bits a n)
  simp only [ho, ↓reduceIte, bits_length, hv, ← ha] at hn
  have he : next (bits a n) = bits 0 n :=
    value_injective (by simp) (by rw [value_bits (Nat.two_pow_pos n)]; omega)
  refine ⟨2 * carryLength (bits a n) + 3, ?_, ?_⟩
  · have := carryLength_le (bits a n); simp only [bits_length] at this; omega
  · simpa [outcome, ho, he] using run_exact (bits a n) older tail

end PNP.TM.BinaryCounter
