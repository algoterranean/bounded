import Std
namespace R1841

variable {ι : Type}
def dot : List ι → (ι → Bool) → (ι → Bool) → Bool
  | [], _, _ => false
  | i :: is, a, b => (a i && b i) ^^ dot is a b

def xorV (a b : ι → Bool) : ι → Bool := fun i => a i ^^ b i

theorem dotXorLeft (xs : List ι) (a b t : ι → Bool) :
    dot xs (xorV a b) t = (dot xs a t ^^ dot xs b t) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [dot, ih, xorV]
    cases a i <;> cases b i <;> cases t i <;>
      cases dot is a t <;> cases dot is b t <;> decide

theorem dotXorRight (xs : List ι) (a b t : ι → Bool) :
    dot xs t (xorV a b) = (dot xs t a ^^ dot xs t b) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [dot, ih, xorV]
    cases a i <;> cases b i <;> cases t i <;>
      cases dot is t a <;> cases dot is t b <;> decide

def lhs : List ((ι → Bool) × Bool) → ι → Bool
  | [] => fun _ => false
  | (r, _) :: rs => xorV r (lhs rs)

def rhs : List ((ι → Bool) × Bool) → Bool
  | [] => false
  | (_, b) :: rs => b ^^ rhs rs

theorem zeroDot (xs : List ι) (t : ι → Bool) :
    dot xs (fun _ => false) t = false := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp [dot, ih]

theorem rowCombination (xs : List ι) (rs : List ((ι → Bool) × Bool))
    (t : ι → Bool) (h : ∀ r ∈ rs, dot xs r.1 t = r.2) :
    dot xs (lhs rs) t = rhs rs := by
  induction rs with
  | nil => exact zeroDot xs t
  | cons r rs ih =>
    rcases r with ⟨a,b⟩
    have h1 : dot xs a t = b := h (a,b) (by simp)
    have h2 : ∀ r ∈ rs, dot xs r.1 t = r.2 :=
      fun r hr => h r (by simp [hr])
    simp only [lhs, rhs, dotXorLeft, h1, ih h2]

theorem forcedCoordinate (xs : List ι) (rows : List ((ι → Bool) × Bool))
    (t : ι → Bool) (root : ι)
    (h : ∀ r ∈ rows, dot xs r.1 t = r.2)
    (dual : dot xs (lhs rows) t = t root) :
    t root = rhs rows := dual.symm.trans (rowCombination xs rows t h)

theorem ambiguity (xs : List ι) (rs : List ((ι → Bool) × Bool))
    (t z : ι → Bool) (cheap : List ι) (root : ι)
    (h : ∀ r ∈ rs, dot xs r.1 t = r.2)
    (null : ∀ r ∈ rs, dot xs r.1 z = false)
    (keep : ∀ i ∈ cheap, z i = false) (flip : z root = true) :
    (∀ r ∈ rs, dot xs r.1 (xorV t z) = r.2) ∧
    (∀ i ∈ cheap, xorV t z i = t i) ∧ xorV t z root ≠ t root := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [dotXorRight, h r hr, null r hr]
    cases r.2 <;> decide
  · intro i hi
    simp [xorV, keep i hi]
  · simp only [xorV, flip]
    cases t root <;> decide

#print axioms dotXorLeft
#print axioms dotXorRight
#print axioms zeroDot
#print axioms rowCombination
#print axioms forcedCoordinate
#print axioms ambiguity
end R1841
