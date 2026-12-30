import Std
namespace Census3039
structure Row where
  weight : Nat
  actual : Bool
  selected : Bool
def valid (r : Row) : Prop := r.selected = true → r.actual = true
def mass : List Row → Nat
  | [] => 0
  | r::rs => (if r.actual then r.weight else 0) + mass rs
def found : List Row → Nat
  | [] => 0
  | r::rs => (if r.selected then r.weight else 0) + found rs
def missed : List Row → Nat
  | [] => 0
  | r::rs => (if r.actual && !r.selected then r.weight else 0) + missed rs

theorem partition (rs : List Row) (h : ∀ r ∈ rs, valid r) :
    mass rs = found rs + missed rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hv := h r (by simp)
    have hh : ∀ t ∈ rs, valid t := by
      intro t ht
      exact h t (by simp [ht])
    have he := ih hh
    cases r with
    | mk w a s =>
      cases a <;> cases s <;> simp_all [valid, mass, found, missed] <;> omega

theorem approximate (rs : List Row) (h : ∀ r ∈ rs, valid r)
    (q e : Nat) (hf : q ≤ found rs) (hm : mass rs ≤ q + e) :
    missed rs ≤ e := by
  have := partition rs h
  omega

theorem exact_census (rs : List Row) (h : ∀ r ∈ rs, valid r)
    (hf : mass rs ≤ found rs) : missed rs = 0 := by
  have := partition rs h
  omega

theorem positive_coordinate (rs : List Row) (r : Row) (hr : r ∈ rs)
    (hw : r.weight > 0) (ha : r.actual = true) (hm : missed rs = 0) :
    r.selected = true := by
  induction rs with
  | nil => simp at hr
  | cons t ts ih =>
    simp only [List.mem_cons] at hr
    simp only [missed] at hm
    rcases hr with h | h
    · subst t
      cases hs : r.selected <;> simp_all
    · exact ih h (by omega)

theorem missed_append (xs ys : List Row) :
    missed (xs ++ ys) = missed xs + missed ys := by
  induction xs with
  | nil => simp [missed]
  | cons x xs ih => simp [missed, ih, Nat.add_assoc]

theorem common_error (xs ys : List Row) (e : Nat)
    (h : missed (xs ++ ys) ≤ e) :
    missed xs ≤ e ∧ missed ys ≤ e := by
  rw [missed_append] at h
  omega

#print axioms partition
#print axioms approximate
#print axioms exact_census
#print axioms positive_coordinate
#print axioms missed_append
#print axioms common_error
end Census3039
