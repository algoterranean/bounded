import Std
namespace Z2411
theorem maximalPack {I P : Type} (valid : P→Prop) (member : P→I→Prop)
    (positive : I→Prop) (size : P→Nat) (p : P) (k : Nat)
    (sz : size p=k)
    (noLarger : ∀ q, valid q→size q≤k)
    (extend : ∀ i, positive i→¬member p i→∃ q,valid q ∧ size q=size p+1) :
    ∀ i, positive i→member p i := by
  classical
  intro i hi
  apply Classical.byContradiction
  intro hm
  obtain ⟨q,hq,hs⟩ := extend i hi hm
  have hh := noLarger q hq
  omega
theorem exactMask {I P : Type} (positive : I→Prop) (member : P→I→Prop) (p : P)
    (cover : ∀ i, positive i→member p i)
    (sound : ∀ i, member p i→positive i) : ∀ i, member p i↔positive i :=
  fun i => ⟨sound i,cover i⟩
theorem noRepairOfNegative (R Q : Bool) (hn : Q=true→R=false)
    (newWitness : R=true) : Q=false := by
  cases h : Q
  · rfl
  · have hh := hn h
    rw [newWitness] at hh
    contradiction
theorem diagonalElapsed (k : Nat) :
    5*2^(k+1)+3*(k+1)=5*2^k+3*k+(5*2^k+3) := by
  rw [Nat.pow_succ]
  omega
theorem selectedNotUniversal (F : Nat→Prop) (i j : Nat)
    (hi : F i) (hj : ¬F j) : (∃ k,F k) ∧ ¬(∀ k,F k) :=
  ⟨⟨i,hi⟩,fun h => hj (h j)⟩
theorem thresholdBoundary (b : Nat) (Y : Nat→Prop)
    (base : Y 0) (top : ¬Y (b+1)) : ∃ k≤b, Y k ∧ ¬Y (k+1) := by
  classical
  apply Classical.byContradiction
  intro h
  have step : ∀ k≤b, Y k→Y (k+1) := by
    intro k hk hy
    apply Classical.byContradiction
    intro hn
    exact h ⟨k,hk,hy,hn⟩
  have run : ∀ k≤b+1, Y k := by
    intro k
    induction k with
    | zero => intro h; exact base
    | succ k ih =>
      intro hk
      exact step k (by omega) (ih (by omega))
  exact top (run (b+1) (by omega))
#print axioms maximalPack
#print axioms exactMask
#print axioms noRepairOfNegative
#print axioms diagonalElapsed
#print axioms selectedNotUniversal
#print axioms thresholdBoundary
end Z2411
