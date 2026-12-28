import Std

namespace ATGAudit1222

def extraBits (ambiguous : Nat → Bool) (tests : List (List Nat)) : Nat :=
  (tests.map (fun t => (t.filter ambiguous).length)).sum

def touchedTests (ambiguous : Nat → Bool) (tests : List (List Nat)) : Nat :=
  (tests.filter (fun t => t.any ambiguous)).length

theorem touched_le_extra (ambiguous : Nat → Bool) (tests : List (List Nat)) :
    touchedTests ambiguous tests ≤ extraBits ambiguous tests := by
  induction tests with
  | nil => simp [touchedTests, extraBits]
  | cons t ts ih =>
    cases h : t.any ambiguous with
    | false =>
      simp [touchedTests, extraBits, h] at ih ⊢
      omega
    | true =>
      have hpos : 0 < (t.filter ambiguous).length := by
        obtain ⟨i, hi, ha⟩ := List.any_eq_true.mp h
        have hm : i ∈ t.filter ambiguous := List.mem_filter.mpr ⟨hi,ha⟩
        exact List.length_pos_of_mem hm
      simp [touchedTests, extraBits, h] at ih ⊢
      omega

theorem violated_le_touched (ambiguous : Nat → Bool) (violated : List Nat → Bool)
    (tests : List (List Nat))
    (h : ∀ t ∈ tests, violated t = true → t.any ambiguous = true) :
    (tests.filter violated).length ≤ touchedTests ambiguous tests := by
  induction tests with
  | nil => simp [touchedTests]
  | cons t ts ih =>
    have hh := ih (fun u hu hv => h u (List.mem_cons_of_mem _ hu) hv)
    have ht := h t (by simp)
    cases hv : violated t <;> cases ha : t.any ambiguous <;>
      simp [touchedTests, hv, ha] at ht hh ⊢ <;> omega

theorem violated_le_extra (ambiguous : Nat → Bool) (violated : List Nat → Bool)
    (tests : List (List Nat))
    (h : ∀ t ∈ tests, violated t = true → t.any ambiguous = true) :
    (tests.filter violated).length ≤ extraBits ambiguous tests :=
  Nat.le_trans (violated_le_touched ambiguous violated tests h) (touched_le_extra ambiguous tests)

theorem weighted_gap (m q D extra violated : Nat)
    (hD : D ≤ q * m) (hv : m ≤ 2 * violated) (he : violated ≤ extra) :
    (2*q + 1)*D ≤ (2*q)*(D+extra) := by
  have h1 : D ≤ (2*q)*extra := calc
    D ≤ q*m := hD
    _ ≤ q*(2*violated) := Nat.mul_le_mul_left q hv
    _ = (2*q)*violated := by ac_rfl
    _ ≤ (2*q)*extra := Nat.mul_le_mul_left (2*q) he
  calc
    (2*q+1)*D = (2*q)*D+D := by simp [Nat.add_mul]
    _ ≤ (2*q)*D+(2*q)*extra := Nat.add_le_add_left h1 _
    _ = (2*q)*(D+extra) := by rw [Nat.mul_add]

#print axioms violated_le_extra
#print axioms weighted_gap

end ATGAudit1222
