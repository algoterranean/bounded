import Std
/- Local budget and displacement lemmas. No native machine is formalized here. -/
namespace ATGFunded
theorem startup (old new s : Nat) (h : new ≤ old+s) (step : 1 ≤ s) :
    new-1 ≤ old+(s-1) := by omega
theorem paid (l r c t : Nat) (hl : l ≤ c) (hr : r ≤ c) (ht : c ≤ t) :
    max l r ≤ t := by omega
theorem centered (p x B : Int) (pos : 2 ≤ B) (lo : x-1 ≤ p) (hi : p ≤ x+2*B)
    (nz : 0 ≤ p) (cur : 0 ≤ x) :
    let goal := max 0 (p-B)
    let y := if goal>x then x+1 else if goal<x then x-1 else x
    0 ≤ p-y ∧ p-y < 2*B := by
  dsimp
  split <;> try split
  all_goals omega
theorem reserve (b d e R : Nat) (h : 4*(d+R) ≤ b) (inc : e ≤ d+R) :
    4*e ≤ b := by omega
theorem seam (R d e charge c : Nat) (h : 2000*(d+4*R) ≤ c)
    (move : e ≤ d+2*R) (fee : charge ≤ 4000*R) :
    charge+2000*e ≤ c := by omega
theorem crossings (s c : Nat) (eq : s ≤ 2*c+2) :
    s+2 ≤ 2*c+4 := by omega
#print axioms startup
#print axioms paid
#print axioms centered
#print axioms reserve
#print axioms seam
#print axioms crossings
end ATGFunded
