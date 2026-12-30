import Std

namespace L2102
-- A single clause coordinate. The xor of selected rows can only be
-- nonzero at a coordinate contained in their Boolean union.
def xorFold : List Bool → Bool
  | [] => false
  | x::xs => xor x (xorFold xs)

def orFold : List Bool → Bool
  | [] => false
  | x::xs => x || orFold xs

theorem xor_support_le_union (xs : List Bool) :
    xorFold xs = true → orFold xs = true := by
  induction xs with
  | nil => simp [xorFold]
  | cons x xs ih =>
      cases x <;> simp_all [xorFold, orFold]

def selected : List (Bool × Bool) → List Bool
  | [] => []
  | (b,x)::xs => (b && x)::selected xs

theorem coefficient_support (xs : List (Bool × Bool)) :
    xorFold (selected xs) = true → orFold (xs.map Prod.snd) = true := by
  induction xs with
  | nil => simp [xorFold, selected]
  | cons p xs ih =>
    cases p with
    | mk b x =>
      cases b <;> cases x <;> simp_all [xorFold, orFold, selected]

-- Coordinates present in generating rows belong to span via singleton
-- linear combinations, so no support loss in passing to their span.
theorem singleton_span (x : Bool) : xorFold (selected [(true,x)]) = x := by
  cases x <;> decide

-- Clause update from stored satisfied bit plus chosen literal.
def hit (prior current : Bool) : Bool := prior || current

theorem hit_fold_append (prior current : List Bool) :
    orFold (prior ++ current) = hit (orFold prior) (orFold current) := by
  induction prior with
  | nil => simp [orFold, hit]
  | cons x xs ih =>
    cases x <;> simp_all [orFold, hit]

-- Closing a clause is exactly testing its accumulated truth.
theorem close_iff (prev next : List Bool) :
    hit (orFold prev) (orFold next) = true ↔ orFold (prev ++ next) = true := by
  rw [hit_fold_append]

-- Future success is monotone in stored clause satisfaction. This permits
-- safe removal of a profile dominated coordinatewise by another reachable
-- profile, if retaining any witness rather than requiring lex-first globally.
theorem hit_dominates (a b c : Bool) (h : a = true → b = true) :
    hit a c = true → hit b c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [hit]

theorem merge_future (a b c : Bool) (h : a = b) : hit a c = hit b c := by rw [h]

#print axioms xor_support_le_union
#print axioms coefficient_support
#print axioms singleton_span
#print axioms hit_fold_append
#print axioms close_iff
#print axioms hit_dominates
#print axioms merge_future
end L2102
