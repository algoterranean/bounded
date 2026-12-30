import PaperII

namespace G1323
open ATG.PaperII

def trueCount (a : Word) (c : List Literal) : Nat := c.countP (litTrue a)

theorem count_bound (a : Word) (c : List Literal) : trueCount a c ≤ c.length := by
  exact List.countP_le_length

theorem count_positive_iff (a : Word) (c : List Literal) :
    0 < trueCount a c ↔ c.any (litTrue a) = true := by
  rw [List.any_eq_true]
  constructor
  · intro h
    classical
    by_cases he : ∃ x, x ∈ c ∧ litTrue a x = true
    · exact he
    · have hz : trueCount a c = 0 := by
        apply List.countP_eq_zero.mpr
        intro l hl ht
        exact he ⟨l,hl,ht⟩
      omega
  · intro h
    by_cases hp : 0 < trueCount a c
    · exact hp
    · have hz : trueCount a c = 0 := by omega
      obtain ⟨l,hl,ht⟩ := h
      exact False.elim ((List.countP_eq_zero.mp hz l hl) ht)

theorem mod_count_clause (a : Word) (c : List Literal) (p : Nat)
    (hp : c.length < p) : trueCount a c % p ≠ 0 ↔ c.any (litTrue a) = true := by
  have h : trueCount a c < p := Nat.lt_of_le_of_lt (count_bound a c) hp
  rw [Nat.mod_eq_of_lt h, ← count_positive_iff]
  omega

def bitI (v : Bool) : Int := if v then 1 else 0
def signI (positive : Bool) : Int := if positive then 1 else -1
def negI (positive : Bool) : Int := if positive then 0 else 1

theorem literal_signed_contribution (a : Word) (l : Literal) (v : Bool)
    (hv : a[l.zeroBasedName]? = some v) :
    bitI (litTrue a l) = negI l.positive + signI l.positive * bitI v := by
  unfold litTrue
  rw [hv]
  cases v <;> cases l.positive <;> decide

theorem block_count_add (a : Word) (c1 c2 : List Literal) :
    trueCount a (c1 ++ c2) = trueCount a c1 + trueCount a c2 := by
  simp [trueCount]

#print axioms count_bound
#print axioms count_positive_iff
#print axioms mod_count_clause
#print axioms literal_signed_contribution
#print axioms block_count_add
end G1323
