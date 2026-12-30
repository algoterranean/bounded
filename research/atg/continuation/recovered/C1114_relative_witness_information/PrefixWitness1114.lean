import Lean
namespace PrefixWitness1114
variable {C : Type}

/-- A local prefix row, translated by its block start. -/
theorem translated_step (step : C → Bool → C) (shift : C → C → C)
    (hcompat : ∀ a y b, shift a (step y b) = step (shift a y) b)
    (r : Nat → C) (x : Nat → Bool) (n : Nat)
    (hrow : ∀ i, i<n → r (i+1) = step (r i) (x i)) :
    ∀ a i, i<n → shift a (r (i+1)) = step (shift a (r i)) (x i) := by
  intro a i hi
  rw [hrow i hi, hcompat]

theorem unique_prefix (step : C → Bool → C) (x : Nat → Bool)
    (a b : Nat → C) (n : Nat) (h0 : a 0 = b 0)
    (ha : ∀ i, i<n → a (i+1) = step (a i) (x i))
    (hb : ∀ i, i<n → b (i+1) = step (b i) (x i)) :
    ∀ i, i≤n → a i = b i := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    rw [ha i (by omega), hb i (by omega), ih (by omega)]

/-- Encoding of a glued row; the local table row for block j is r j. -/
def glue (L : Nat) (shift : C → C → C) (h : Nat → C) (r : Nat → Nat → C) (i : Nat) :=
  shift (h (i/L)) (r (i/L) (i%L))

/-- The two exact boundary cases for quotient/remainder. -/
theorem next_coordinates (i L : Nat) (hL : 0<L) :
    ((i+1)/L = i/L ∧ (i+1)%L = i%L+1) ∨
    ((i+1)/L = i/L+1 ∧ (i+1)%L = 0 ∧ i%L+1=L) := by
  have hr := Nat.mod_lt i hL
  have h := Nat.mod_add_div i L
  by_cases hw : i%L+1=L
  · right
    have hsum : i+1=L*(i/L+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hsum]
    simp [hL, hw]
  · left
    have hsum : i+1=(i%L+1)+L*(i/L) := by omega
    have hlt : i%L+1<L := by omega
    rw [hsum, Nat.add_mul_div_left _ _ hL, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.zero_add]
    exact ⟨rfl,rfl⟩
    
/-- Every decoded global step follows from local-table steps and boundary starts.
The assumptions ask for supplied rows only, never an unbounded trace generator. -/
theorem glue_step (step : C → Bool → C) (shift : C → C → C) (zero : C)
    (hcompat : ∀ a y b, shift a (step y b) = step (shift a y) b)
    (hzero : ∀ a, shift a zero = a)
    (L : Nat) (hL : 0<L) (x : Nat → Bool)
    (h : Nat → C) (r : Nat → Nat → C)
    (hr0 : ∀ j, r j 0 = zero)
    (hr : ∀ j k, k<L → r j (k+1) = step (r j k) (x (L*j+k)))
    (hb : ∀ j, h (j+1) = shift (h j) (r j L))
    (i : Nat) :
    glue L shift h r (i+1) = step (glue L shift h r i) (x i) := by
  have hcoord : L*(i/L)+i%L=i := by
    have z := Nat.mod_add_div i L
    omega
  have hrow := hr (i/L) (i%L) (Nat.mod_lt i hL)
  rw [hcoord] at hrow
  rcases next_coordinates i L hL with ⟨hd,hm⟩ | ⟨hd,hm,he⟩
  · simp only [glue, hd, hm]
    rw [hrow,hcompat]
  · simp only [glue, hd, hm, hr0, hzero, hb]
    have hv : r (i/L) L = step (r (i/L) (i%L)) (x i) := by
      calc
        r (i/L) L = r (i/L) (i%L+1) := congrArg (r (i/L)) he.symm
        _ = _ := hrow
    rw [hv, hcompat]

theorem glue_initial (shift : C → C → C) (zero : C)
    (hzero : ∀ a, shift a zero = a) (L : Nat) (h : Nat → C)
    (r : Nat → Nat → C) (hr : r 0 0=zero) :
    glue L shift h r 0 = h 0 := by simp [glue, hr, hzero]

/-- The row-wise version needs only the actually supplied local row
and, at a boundary, the actual adjacent start. -/
theorem glue_step_local (step : C → Bool → C) (shift : C → C → C) (zero : C)
    (hcompat : ∀ a y b, shift a (step y b) = step (shift a y) b)
    (hzero : ∀ a, shift a zero = a)
    (L : Nat) (hL : 0<L) (x : Nat → Bool)
    (h : Nat → C) (r : Nat → Nat → C) (i : Nat)
    (hr0 : i%L+1=L → r (i/L+1) 0=zero)
    (hrow : r (i/L) (i%L+1) = step (r (i/L) (i%L)) (x i))
    (hb : i%L+1=L → h (i/L+1) = shift (h (i/L)) (r (i/L) L)) :
    glue L shift h r (i+1) = step (glue L shift h r i) (x i) := by
  rcases next_coordinates i L hL with ⟨hd,hm⟩ | ⟨hd,hm,he⟩
  · simp only [glue, hd, hm]
    rw [hrow,hcompat]
  · simp only [glue, hd, hm, hr0 he, hzero, hb he]
    have hv : r (i/L) L = step (r (i/L) (i%L)) (x i) := by
      calc
        r (i/L) L = r (i/L) (i%L+1) := congrArg (r (i/L)) he.symm
        _ = _ := hrow
    rw [hv, hcompat]

def modShift (q a y : Nat) : Nat := (a+y)%q
def modStep (q y : Nat) (b : Bool) : Nat := (y+(if b then 1 else 0))%q

theorem modShift_compat (q a y : Nat) (b : Bool) :
    modShift q a (modStep q y b) = modStep q (modShift q a y) b := by
  simp only [modShift, modStep]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

theorem modShift_zero (q a : Nat) (ha : a<q) : modShift q a 0=a := by
  simp [modShift, Nat.mod_eq_of_lt ha]

def parityClause (x a b : Bool) : Prop :=
    if x then (a || b) = true ∧ (!a || !b) = true
    else (!a || b) = true ∧ (a || !b) = true

theorem clause_exact (x a b : Bool) :
    parityClause x a b ↔ b = xor a x := by
  cases x <;> cases a <;> cases b <;> simp [parityClause]

theorem path_2cnf_exact (x : Nat → Bool) (r : Nat → Bool) (n : Nat) :
    (r 0 = false ∧ ∀ i, i<n → parityClause (x i) (r i) (r (i+1))) ↔
    (r 0 = false ∧ ∀ i, i<n → r (i+1) = xor (r i) (x i)) := by
  constructor <;> rintro ⟨h0,hr⟩
  · exact ⟨h0,fun i hi => (clause_exact _ _ _).mp (hr i hi)⟩
  · exact ⟨h0,fun i hi => (clause_exact _ _ _).mpr (hr i hi)⟩

#print axioms translated_step
#print axioms unique_prefix
#print axioms next_coordinates
#print axioms glue_step
#print axioms glue_initial
#print axioms glue_step_local
#print axioms modShift_compat
#print axioms modShift_zero
#print axioms clause_exact
#print axioms path_2cnf_exact
end PrefixWitness1114
