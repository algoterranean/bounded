import Std
namespace CycleZ1678

def llen (y : Nat) : Nat :=
  if y=0 then 0 else llen (y/2)+1
termination_by y
decreasing_by omega

def bitAt (x j : Nat) : Nat := (x/2^j)%2

def nextDiff (r j x z : Nat) : Nat :=
  if r≠0 then r else if bitAt x j=bitAt z j then 0 else j+1

def fd (y x z : Nat) : Nat :=
  if y=0 then 0 else nextDiff (fd (y/2) x z) (llen (y/2)) x z
termination_by y
decreasing_by omega

theorem fd_bound (y x z : Nat) : fd y x z ≤ llen y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hy : y=0
    · subst y; rw [fd,llen]; simp
    · have hb := ih (y/2) (by omega)
      rw [fd,if_neg hy]
      have hs : llen y=llen (y/2)+1 := by
        rw [llen,if_neg hy]
      rw [hs]
      unfold nextDiff
      split
      · omega
      · split <;> omega

def pref (x : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => pref x j + 2^j * bitAt x j

theorem bit_small (x j : Nat) : bitAt x j≤1 := by
  unfold bitAt
  omega

theorem div_double (x j : Nat) :
    x/2^j = 2*(x/2^(j+1))+bitAt x j := by
  rw [bitAt,Nat.pow_succ, ←Nat.div_div_eq_div_mul]
  have h := Nat.mod_add_div (x/2^j) 2
  omega

theorem pref_decomposition (x j : Nat) :
    pref x j+2^j*(x/2^j)=x := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    rw [pref,Nat.pow_succ,Nat.mul_assoc]
    calc
      pref x j + 2^j * bitAt x j + 2^j * (2 * (x / (2 ^ j * 2))) =
        pref x j + 2^j * (2*(x/2^(j+1))+bitAt x j) := by
          rw [Nat.pow_succ,Nat.mul_add,Nat.add_assoc,Nat.add_comm (2^j*bitAt x j)]
      _ = x := by rw [←div_double]; exact ih

theorem no_diff_same_prefix (y x z : Nat) (h : fd y x z=0) :
    pref x (llen y)=pref z (llen y) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hy : y=0
    · subst y; rw [llen]; simp [pref]
    · rw [fd,if_neg hy,nextDiff] at h
      have hOld : fd (y/2) x z=0 := by
        by_cases hh : fd (y/2) x z≠0
        · rw [if_pos hh] at h; exact h
        · omega
      have hBit : bitAt x (llen (y/2))=bitAt z (llen (y/2)) := by
        rw [if_neg (by omega : ¬fd (y/2) x z≠0)] at h
        by_cases hb : bitAt x (llen (y/2))=bitAt z (llen (y/2))
        · exact hb
        · rw [if_neg hb] at h; omega
      have hOldPrefix := ih (y/2) (by omega) hOld
      rw [llen,if_neg hy,pref,pref,hOldPrefix,hBit]

theorem no_diff_equal_bounded (y x z : Nat) (h : fd y x z=0)
    (hx : x/2^(llen y)=0) (hz : z/2^(llen y)=0) : x=z := by
  have h1 := pref_decomposition x (llen y)
  have h2 := pref_decomposition z (llen y)
  rw [hx,Nat.mul_zero,Nat.add_zero] at h1
  rw [hz,Nat.mul_zero,Nat.add_zero] at h2
  exact h1.symm.trans ((no_diff_same_prefix y x z h).trans h2)

#print axioms fd_bound
#print axioms div_double
#print axioms pref_decomposition
#print axioms no_diff_same_prefix
#print axioms no_diff_equal_bounded
end CycleZ1678
