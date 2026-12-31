import Std
namespace R3333

def row (b t i : Nat) : List Bool :=
  List.ofFn (fun j : Fin (t+1) => j.val == min t (b^i))

def rows (b t : Nat) : Nat → List Bool
  | 0 => []
  | i+1 => rows b t i ++ row b t i

theorem rows_len (b t k : Nat) : (rows b t k).length = k*(t+1) := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    simp [rows,row,ih,Nat.succ_mul]

theorem row_bit (b t i j : Nat) (hj : j≤t) :
    (row b t i)[j]? = some (j == min t (b^i)) := by
  unfold row
  rw [List.getElem?_ofFn, dif_pos (show j<t+1 by omega)]

/-- Exact random access to the flattened one-hot clipped clock payload. -/
theorem clock_payload_bit (b t k i j : Nat) (hi : i<k) (hj : j≤t) :
    (rows b t k)[i*(t+1)+j]? = some (j == min t (b^i)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [rows]
    by_cases h : i<k
    · rw [List.getElem?_append_left]
      · exact ih h
      · rw [rows_len]
        have hmul := Nat.mul_le_mul_right (t+1) (show i+1≤k by omega)
        rw [Nat.add_mul] at hmul
        omega
    · have he : i=k := by omega
      subst i
      rw [List.getElem?_append_right]
      · rw [rows_len]
        have hs : k*(t+1)+j-k*(t+1)=j := by omega
        rw [hs]
        exact row_bit b t k j hj
      · rw [rows_len];omega

theorem clock_marker (b t d : Nat) :
    (rows b t (d+1) ++ [true])[(d+1)*(t+1)]? = some true := by
  rw [List.getElem?_append_right]
  · rw [rows_len]
    simp
  · rw [rows_len]
    exact Nat.le_refl _

/-- At a cleaned terminal row, only the live verdict bit distinguishes
    these two canonical summaries. -/
def cleanRow (q n t : Nat) (yes : Bool) : List Bool :=
  List.ofFn (fun j : Fin (q+2) => j.val == (if yes then q else q+1)) ++
  List.ofFn (fun j : Fin (n+2) => j.val == 0) ++
  (List.replicate 5 (List.ofFn (fun j : Fin (t+1) => j.val == 0))).flatten ++
  List.replicate (10*(t+1)) false

theorem clean_verdict (q n t : Nat) (yes : Bool) (j : Nat) (hj : j<q+2) :
    (cleanRow q n t yes)[j]? = some (j == (if yes then q else q+1)) := by
  unfold cleanRow
  rw [List.getElem?_append_left,List.getElem?_append_left,List.getElem?_append_left]
  · rw [List.getElem?_ofFn, dif_pos hj]
  · simpa
  · simp
    omega
  · simp
    omega

/-- The actual sign path appears in the menu. Selecting it is unnecessary
    for a positive witness decoder whose output is independently checked. -/
theorem cover_signs {A W : Type} (menu : List A) (act : A) (h : act∈menu)
    (decode : A→W) (Val : W→Prop) (good : Val (decode act)) :
    ∃ w∈menu.map decode, Val w :=
  ⟨decode act,List.mem_map.mpr ⟨act,h,rfl⟩,good⟩

#print axioms rows_len
#print axioms row_bit
#print axioms clock_payload_bit
#print axioms clock_marker
#print axioms clean_verdict
#print axioms cover_signs
end R3333
