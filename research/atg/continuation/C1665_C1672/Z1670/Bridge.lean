import Std
namespace CycleZ1670
theorem no_first_mismatch {A : Type} (x y : Nat → A) (N i : Nat)
    (hi : i≤N) (h0 : x 0=y 0)
    (localStep : ∀ j<N, x j=y j → x (j+1)=y (j+1))
    (before : ∀ j<i, x j=y j) : x i=y i := by
  cases i with
  | zero => exact h0
  | succ j =>
    exact localStep j (by omega) (before j (by omega))
theorem rank_pivot_increment (pre p : Nat) (hp : 1≤p) :
    pre*(2*p)+(p-1)+1 = pre*(2*p)+p := by omega
theorem canonical_rank_first (r : Nat → Nat) (N i : Nat)
    (hi : i≤N) (h0 : r 0=0)
    (inc : ∀ j<N, r (j+1)=r j+1)
    (before : ∀ j<i, r j=j) : r i=i := by
  cases i with
  | zero => exact h0
  | succ j =>
    rw [inc j (by omega),before j (by omega)]
theorem shared_record_verdict {A : Type} (sim r1 r2 : A)
    (h1 : r1=sim) (h2 : r2=sim) : r1=r2 := h1.trans h2.symm
theorem open_branch_preserves (p c0 c1 : Bool)
    (localChild : p=true → c0=true ∨ c1=true) (hp : p=true) :
    (if c0=true then c0 else c1)=true := by
  cases c0 <;> simp_all
theorem prefix_test_first (test : Nat → Bool) (N i : Nat) (hi : i≤N)
    (h0 : test 0=true) (step : ∀ j<N, test j=true → test (j+1)=true)
    (before : ∀ j<i, test j=true) : test i=true := by
  cases i with
  | zero => exact h0
  | succ j => exact step j (by omega) (before j (by omega))
theorem record_time_bound (rank t row L : Nat) (hw : 1≤row)
    (h : L=rank+(t+1)*row+1) : t≤L := by
  have hmul := Nat.mul_le_mul_left (t+1) hw
  simp at hmul
  omega
#print axioms no_first_mismatch
#print axioms rank_pivot_increment
#print axioms canonical_rank_first
#print axioms shared_record_verdict
#print axioms open_branch_preserves
#print axioms prefix_test_first
#print axioms record_time_bound
end CycleZ1670
