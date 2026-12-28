import Std
namespace A1242

def value : List Bool → Nat
| [] => 0
| b::bs => (if b then 1 else 0) + 2 * value bs

def decBits : List Bool → List Bool
| [] => []
| true::bs => false::bs
| false::bs => true::decBits bs

theorem decBits_length (bs : List Bool) : (decBits bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [decBits, ih]

theorem decBits_positive (bs : List Bool) (h : 0 < value bs) :
    value (decBits bs) + 1 = value bs := by
  induction bs with
  | nil => simp [value] at h
  | cons b bs ih =>
    cases b
    · have hp : 0 < value bs := by simp [value] at h; omega
      have hi := ih hp
      simp [value, decBits]
      omega
    · simp [value, decBits] <;> omega

def tickCost (L : Nat) : Nat := 1 + L + 1 + L + 1

theorem tickCost_exact (L : Nat) : tickCost L = 2*L+3 := by simp [tickCost]; omega

def runCost (L : Nat) : Nat → Nat
| 0 => 0
| h+1 => runCost L h + tickCost L

theorem runCost_exact (L H : Nat) : runCost L H = H * (2*L+3) := by
  induction H with
  | zero => simp [runCost]
  | succ h ih => simp only [runCost, ih, tickCost_exact, Nat.succ_mul]

theorem horizon_dominates (b C K a : Nat) (hb : 2 ≤ b)
    (hC : C ≤ b) (ha : K+1 ≤ a) : C * b^K ≤ b^a := by
  calc
    C*b^K ≤ b*b^K := Nat.mul_le_mul_right _ hC
    _ = b^(K+1) := by simp [Nat.pow_succ, Nat.mul_comm]
    _ ≤ b^a := Nat.pow_le_pow_right (by omega) ha

theorem phase_decompose (L t : Nat) :
    t = (t / tickCost L) * tickCost L + t % tickCost L ∧ t % tickCost L < tickCost L := by
  have hp : 0 < tickCost L := by simp [tickCost]
  constructor
  · have hh := Nat.mod_add_div t (tickCost L)
    simpa [Nat.mul_comm, Nat.add_comm] using hh.symm
  · exact Nat.mod_lt _ hp

#print axioms decBits_length
#print axioms decBits_positive
#print axioms tickCost_exact
#print axioms runCost_exact
#print axioms horizon_dominates
#print axioms phase_decompose
end A1242
