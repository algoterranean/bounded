import Std
namespace R3533

def clip (b t : Nat) : Nat → Nat
  | 0 => min t 1
  | d+1 => min t (b * clip b t d)

theorem two_power_cap (n d : Nat) : 2^d ≤ (n+2)^d :=
  Nat.pow_le_pow_left (by omega) _

theorem unary_pay (n p elapsed : Nat) (h : elapsed ≤ 2^p) :
    elapsed ≤ (n+2)^p := Nat.le_trans h (two_power_cap n p)

theorem binary_pay (n p elapsed : Nat) (h : elapsed ≤ 2^(2^p)) :
    elapsed ≤ (n+2)^(2^p) := Nat.le_trans h (two_power_cap n (2^p))

/-- Literal loader/rewind/body state intervals and remapped terminal signs. -/
def shiftedDest (m q dest : Nat) : Nat := 2*m+dest

theorem shift_live (m q dest : Nat) (h : dest < q) :
    shiftedDest m q dest < 2*m+q := by unfold shiftedDest; omega

theorem shift_yes (m q : Nat) : shiftedDest m q q = 2*m+q := rfl
theorem shift_no (m q : Nat) : shiftedDest m q (q+1) = (2*m+q)+1 := by
  unfold shiftedDest; omega

theorem loader_dest (m i : Nat) (h : i<m) : i+1≤m := by omega
theorem rewind_dest (m i : Nat) (h : m≤i) (h' : i<2*m) :
    m≤i+1 ∧ i+1≤2*m := by omega

#print axioms two_power_cap
#print axioms unary_pay
#print axioms binary_pay
#print axioms shift_live
#print axioms shift_yes
#print axioms shift_no
#print axioms loader_dest
#print axioms rewind_dest
end R3533
