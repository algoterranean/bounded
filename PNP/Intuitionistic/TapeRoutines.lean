import PNP.Intuitionistic.ThreeSymbolMachine

/-! Exact tape-segment scans for finite three-symbol programs. -/
namespace PNP.Intuitionistic.SATArithmetic

def Program.instruction {n : Nat} (p : Program n) (q : Fin n) (s : Fin 3) : Instruction n :=
  p.transition ⟨3 * q.val + s.val, by have := q.isLt; have := s.isLt; omega⟩

theorem Program.ofFunction_instruction {n : Nat} (start q : Fin n)
    (action : Fin n → Fin 3 → Instruction n) (s : Fin 3) :
    (Program.ofFunction start action).instruction q s = action q s := by
  have hq := q.isLt
  have hs := s.isLt
  have hd : (⟨(3 * q.val + s.val) / 3, by omega⟩ : Fin n) = q := Fin.ext (by change (3 * q.val + s.val) / 3 = q.val; omega)
  have hm : (⟨(3 * q.val + s.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = s := Fin.ext (by change (3 * q.val + s.val) % 3 = s.val; omega)
  simp only [Program.ofFunction, Program.instruction, hd, hm]

theorem Program.step_running {n : Nat} (p : Program n) (q : Fin n) (t : Tape3) :
    p.step ⟨running3 q, t⟩ = ⟨(p.instruction q t.head).next,
      t.act (p.instruction q t.head).write (p.instruction q t.head).direction⟩ := by
  simp only [Program.step, running3, show ¬ q.val + 2 < 2 by omega, ↓reduceDIte,
    Nat.add_sub_cancel, Program.instruction]

def Tape3.fromRight (L R : List (Fin 3)) : Tape3 := ⟨L, R.headD 0, R.tail⟩
def Tape3.fromLeft (L R : List (Fin 3)) : Tape3 := ⟨L.tail, L.headD 0, R⟩

theorem Tape3.fromRight_rightCode (L R : List (Fin 3)) : (Tape3.fromRight L R).rightCode = stackCode R := by
  cases R <;> rfl

theorem stackCode_append_zero (xs : List (Fin 3)) : stackCode (xs ++ [0]) = stackCode xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp only [List.cons_append, stackCode, ih]

theorem Program.step_right {n : Nat} (p : Program n) (q : Fin n) (s w : Fin 3)
    (next : Fin (n + 2)) (L R : List (Fin 3)) (h : p.instruction q s = ⟨next, w, 1⟩) :
    p.step ⟨running3 q, Tape3.fromRight L (s :: R)⟩ =
      ⟨next, Tape3.fromRight (w :: L) R⟩ := by
  rw [p.step_running]
  simp only [Tape3.fromRight, List.headD_cons, List.tail_cons]
  change Config3.mk (p.instruction q s).next _ = _
  rw [h]
  rfl

theorem Program.step_left {n : Nat} (p : Program n) (q : Fin n) (s w : Fin 3)
    (next : Fin (n + 2)) (L R : List (Fin 3)) (h : p.instruction q s = ⟨next, w, 0⟩) :
    p.step ⟨running3 q, Tape3.fromRight L (s :: R)⟩ =
      ⟨next, Tape3.fromLeft L (w :: R)⟩ := by
  rw [p.step_running]
  simp only [Tape3.fromRight, List.headD_cons, List.tail_cons]
  change Config3.mk (p.instruction q s).next _ = _
  rw [h]
  rfl

theorem Program.step_fromLeft {n : Nat} (p : Program n) (q : Fin n) (s w : Fin 3)
    (next : Fin (n + 2)) (L R : List (Fin 3)) (h : p.instruction q s = ⟨next, w, 0⟩) :
    p.step ⟨running3 q, Tape3.fromLeft (s :: L) R⟩ =
      ⟨next, Tape3.fromLeft L (w :: R)⟩ := p.step_left q s w next L R h

theorem Program.chain {n : Nat} {p : Program n} {c d e : Config3 n} {i j : Nat}
    (h : p.runFrom c i = d) (h' : p.runFrom d j = e) : p.runFrom c (i + j) = e := by
  rw [p.runFrom_add, h, h']

theorem Program.scan_right {n : Nat} (p : Program n) (q : Fin n) (write : Fin 3 → Fin 3)
    (word L R : List (Fin 3))
    (h : ∀ s ∈ word, p.instruction q s = ⟨running3 q, write s, 1⟩) :
    p.runFrom ⟨running3 q, Tape3.fromRight L (word ++ R)⟩ word.length =
      ⟨running3 q, Tape3.fromRight ((word.map write).reverse ++ L) R⟩ := by
  induction word generalizing L with
  | nil => rfl
  | cons s word ih =>
      rw [List.length_cons, Nat.add_comm word.length 1, p.runFrom_add]
      change p.runFrom (p.step ⟨running3 q, Tape3.fromRight L (s :: (word ++ R))⟩) word.length = _
      rw [p.step_right q s (write s) (running3 q) L (word ++ R) (h s (by simp))]
      simpa [List.map_cons, List.reverse_cons, List.append_assoc] using
        ih (write s :: L) (fun t ht => h t (by simp [ht]))

theorem Program.scan_left {n : Nat} (p : Program n) (q : Fin n) (write : Fin 3 → Fin 3)
    (word L R : List (Fin 3))
    (h : ∀ s ∈ word, p.instruction q s = ⟨running3 q, write s, 0⟩) :
    p.runFrom ⟨running3 q, Tape3.fromLeft (word ++ L) R⟩ word.length =
      ⟨running3 q, Tape3.fromLeft L ((word.map write).reverse ++ R)⟩ := by
  induction word generalizing R with
  | nil => rfl
  | cons s word ih =>
      rw [List.length_cons, Nat.add_comm word.length 1, p.runFrom_add]
      change p.runFrom (p.step ⟨running3 q, Tape3.fromLeft (s :: (word ++ L)) R⟩) word.length = _
      rw [p.step_fromLeft q s (write s) (running3 q) (word ++ L) R (h s (by simp))]
      simpa [List.map_cons, List.reverse_cons, List.append_assoc] using
        ih (write s :: R) (fun t ht => h t (by simp [ht]))

end PNP.Intuitionistic.SATArithmetic
