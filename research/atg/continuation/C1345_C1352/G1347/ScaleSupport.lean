import PaperII

namespace G1347
open ATG.PaperII

def posZero : Literal := ⟨0,true⟩
def negZero : Literal := ⟨0,false⟩
def P : List Literal := [posZero, negZero]
def Q : List Literal := [negZero, posZero]

theorem tagP_satisfied (b : Bool) (a : Word) : P.any (litTrue (b::a)) = true := by
  cases b <;> simp [P,posZero,negZero,litTrue]

theorem tagQ_satisfied (b : Bool) (a : Word) : Q.any (litTrue (b::a)) = true := by
  cases b <;> simp [Q,posZero,negZero,litTrue]

theorem distinct_tags : P ≠ Q := by decide

theorem tag_raw_lengths : (encodeClause P).length=24 ∧ (encodeClause Q).length=24 := by decide

theorem two_parameter_inverse {a b n : Nat} (ha : a ≤ b) (hb : b ≤ n) :
    ∃ i ∈ List.range (n+1), ∃ j ∈ List.range (n+1), i=a ∧ j=b := by
  refine ⟨a,?_,b,?_,rfl,rfl⟩ <;> simp at * <;> omega

theorem square_envelope {cost s : Nat} (h : cost < (s+1)^2) : cost ≤ (s+1)^2 := Nat.le_of_lt h

#print axioms tagP_satisfied
#print axioms tagQ_satisfied
#print axioms distinct_tags
#print axioms tag_raw_lengths
#print axioms two_parameter_inverse
#print axioms square_envelope
end G1347
