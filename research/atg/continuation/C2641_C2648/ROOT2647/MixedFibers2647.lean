import Std
namespace MixedFibers2647

def powerSum (e : Nat) := 0^e + 1^e + 2^e
def charge : List Nat → Nat
  | [] => 1
  | e::es => powerSum e * charge es

theorem low_degree_coordinate (es : List Nat) (h : es.sum < 2*es.length) :
    ∃ e ∈ es, e < 2 := by
  induction es with
  | nil => simp at h
  | cons a as ih =>
    by_cases ha : a < 2
    · exact ⟨a, by simp, ha⟩
    · have hh : as.sum < 2*as.length := by
        simp only [List.sum_cons,List.length_cons] at h
        omega
      obtain ⟨e,he,hlo⟩ := ih hh
      exact ⟨e,List.mem_cons_of_mem a he,hlo⟩

theorem powerSum_low (e : Nat) (h : e < 2) : 3 ∣ powerSum e := by
  have he : e=0 ∨ e=1 := by omega
  rcases he with rfl|rfl <;> decide

theorem charge_zero_mod3 (es : List Nat)
    (h : ∃ e ∈ es, e < 2) : 3 ∣ charge es := by
  induction es with
  | nil => simp at h
  | cons a as ih =>
    obtain ⟨e,he,hlo⟩ := h
    simp only [charge]
    rcases List.mem_cons.mp he with rfl|hm
    · exact Nat.dvd_mul_right_of_dvd (powerSum_low e hlo) _
    · exact Nat.dvd_mul_left_of_dvd (ih ⟨e,hm,hlo⟩) _

theorem low_degree_charge (es : List Nat) (h : es.sum < 2*es.length) :
    3 ∣ charge es := charge_zero_mod3 es (low_degree_coordinate es h)

theorem divisible_row_sum (xs : List Nat) (d : Nat)
    (h : ∀ x ∈ xs, d ∣ x) : d ∣ xs.sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.sum_cons]
    exact Nat.dvd_add (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- Two different slice partitions must count THE SAME actual fiber. -/
theorem mixed_six (total : Nat) (binarySlices ternarySlices : List Nat)
    (hb : binarySlices.sum = total) (ht : ternarySlices.sum = total)
    (bdiv : ∀ n ∈ binarySlices, 2 ∣ n)
    (tdiv : ∀ n ∈ ternarySlices, 3 ∣ n) : 6 ∣ total := by
  have b : 2 ∣ total := hb ▸ divisible_row_sum binarySlices 2 bdiv
  have t : 3 ∣ total := ht ▸ divisible_row_sum ternarySlices 3 tdiv
  omega

theorem mixed_sparse_zero (total : Nat) (binarySlices ternarySlices : List Nat)
    (hb : binarySlices.sum = total) (ht : ternarySlices.sum = total)
    (bdiv : ∀ n ∈ binarySlices, 2 ∣ n)
    (tdiv : ∀ n ∈ ternarySlices, 3 ∣ n) (amb : total < 6) : total = 0 := by
  have h := mixed_six total binarySlices ternarySlices hb ht bdiv tdiv
  omega

/-- Individual divisors do not imply zero at the same ambiguity budget. -/
theorem sharp_individual :
    (∃ n : Nat, 0 < n ∧ n < 6 ∧ 2 ∣ n) ∧
    (∃ n : Nat, 0 < n ∧ n < 6 ∧ 3 ∣ n) := by
  exact ⟨⟨2,by decide⟩,⟨3,by decide⟩⟩

#print axioms low_degree_coordinate
#print axioms powerSum_low
#print axioms charge_zero_mod3
#print axioms low_degree_charge
#print axioms divisible_row_sum
#print axioms mixed_six
#print axioms mixed_sparse_zero
#print axioms sharp_individual
end MixedFibers2647
