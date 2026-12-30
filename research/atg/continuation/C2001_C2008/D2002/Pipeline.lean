import Std
namespace D2002

def pair (b : Bool) : List Nat := [1, if b then 2 else 1]
def encodePairs (bs : List Bool) : List Nat := bs.flatMap pair
def frame (bs : List Bool) : List Nat := [2,1] ++ encodePairs bs ++ [2,2]

theorem pair_append (a b : List Bool) :
    encodePairs (a++b)=encodePairs a++encodePairs b := by
  simp [encodePairs]

theorem pair_length (a : List Bool) : (encodePairs a).length=2*a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp [encodePairs,pair] at ih ⊢
    cases x <;> omega

theorem framed_length (a : List Bool) : (frame a).length=2*a.length+4 := by
  simp [frame,pair_length]

def block (origin : Bool) : List Nat := [if origin then 2 else 1,0,if origin then 2 else 1,0,if origin then 2 else 1]

theorem origin_blank : block true = [2,0,2,0,2] := rfl
theorem regular_blank : block false = [1,0,1,0,1] := rfl

theorem erase_from_last (j : Nat) (hj : 0<j) :
    5*j+4-9 = 5*(j-1) := by omega

theorem composition_cost (p t a c : Nat)
    (h : a≤c*((p+1)*(p+1)+(t+1)*(t+1))) :
    a≤c*(p+t+2)*(p+t+2) := by
  have h1 : (p+1)*(p+1)+(t+1)*(t+1) ≤ (p+t+2)*(p+t+2) := by
    calc
      (p+1)*(p+1)+(t+1)*(t+1) ≤ (p+1)*(p+t+2)+(t+1)*(p+t+2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ = (p+t+2)*(p+t+2) := by
        rw [←Nat.add_mul]
        congr 1
        omega
  calc
    a ≤ c*((p+1)*(p+1)+(t+1)*(t+1)) := h
    _ ≤ c*((p+t+2)*(p+t+2)) := Nat.mul_le_mul_left _ h1
    _ = c*(p+t+2)*(p+t+2) := by rw [Nat.mul_assoc]

theorem two_stage_degree (b a d p t : Nat)
    (hb : 2 ≤ b) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hp : p ≤ b^a) (ht : t ≤ (p+2)^d) :
    let D := (a+2)*(d+1)
    p ≤ b^D ∧ t ≤ b^D := by
  dsimp only
  let D := (a+2)*(d+1)
  have hD1 : a ≤ D := by
    unfold D
    simp [Nat.mul_add]
    omega
  have hpos : 1 ≤ b^a := by
    exact Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have hb2 : 4 ≤ b^2 := Nat.le_trans (by decide : 4 ≤ (2:Nat)^2) (Nat.pow_le_pow_left hb 2)
  have hp2 : p+2 ≤ b^(a+2) := by
    rw [Nat.pow_add]
    have hh : 4*b^a ≤ b^a*b^2 := by
      rw [Nat.mul_comm 4]
      exact Nat.mul_le_mul_left _ hb2
    omega
  have hD2 : (a+2)*d ≤ D := by unfold D; simp [Nat.mul_add]
  constructor
  · exact Nat.le_trans hp (Nat.pow_le_pow_right (by omega) hD1)
  · calc
      t ≤ (p+2)^d := ht
      _ ≤ (b^(a+2))^d := Nat.pow_le_pow_left hp2 d
      _ = b^((a+2)*d) := (Nat.pow_mul _ _ _).symm
      _ ≤ b^D := Nat.pow_le_pow_right (by omega) hD2

#print axioms pair_append
#print axioms pair_length
#print axioms framed_length
#print axioms origin_blank
#print axioms regular_blank
#print axioms erase_from_last
#print axioms composition_cost
#print axioms two_stage_degree
end D2002
