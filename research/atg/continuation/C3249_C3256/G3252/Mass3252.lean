import Std
namespace ATG.Mass3252

/-- If at least 2/3 of a prefix mass terminates at the prefix, the signed
    terminal-minus-continuing gap is at least a third. -/
theorem terminal_gap (T C N : Nat) (hN : T+C=N) (h : 2*N ≤ 3*T) :
    N ≤ 3*(T-C) := by omega

/-- A live prefix can lose at most 3m in mass at one selected child. -/
theorem prefix_extension (base N child m k : Nat)
    (h1 : base ≤ (3*m)^k*N) (h2 : N ≤ 3*m*child) :
    base ≤ (3*m)^(k+1)*child := by
  calc
    base ≤ (3*m)^k*N := h1
    _ ≤ (3*m)^k*(3*m*child) := Nat.mul_le_mul_left _ h2
    _ = (3*m)^(k+1)*child := by simp [Nat.pow_succ,Nat.mul_assoc]

/-- At stop depth k, the normalized terminal/continuing gap. -/
theorem prefix_stop (base N T C m k : Nat)
    (h1 : base ≤ (3*m)^k*N) (hN : T+C=N) (hT : 2*N≤3*T) :
    base ≤ 3*((3*m)^k*(T-C)) := by
  calc
    base ≤ (3*m)^k*N := h1
    _ ≤ (3*m)^k*(3*(T-C)) := Nat.mul_le_mul_left _ (terminal_gap T C N hN hT)
    _ = _ := by
      rw [← Nat.mul_assoc, Nat.mul_comm ((3*m)^k) 3, Nat.mul_assoc]

/-- A conservative majority-fallback predictor is correct on all exact
    terminal inputs, possibly wrong on all continuers, and at least half
    the outside inputs. No constant-round assumption is used. -/
theorem predictor_advantage (T C V goodOutside total good : Nat)
    (ht : total=T+C+V) (hv : 2*goodOutside≥V)
    (hg : good≥T+goodOutside) (hTC : T≥C) :
    2*good ≥ total+(T-C) := by omega

/-- A conjunction of decidable coordinate conditions has a negative
    certificate at some coordinate, independently of number of conditions. -/
theorem failed_conjunction {I : Type} (P : I → Prop)
    (h : ¬ ∀ i, P i) : ∃ i, ¬ P i := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  intro i
  apply Classical.byContradiction
  intro hP
  exact hn ⟨i,hP⟩

/-- A single-bit change is essential to the all-coordinate equality
    predicate even when all other values are fixed. -/
theorem sole_mismatch {I : Type} [DecidableEq I] (g : I → Bool) (i : I) :
    (¬ ∀ j, (if j=i then !(g j) else g j)=g j) ∧
      (∀ j, j≠i → (if j=i then !(g j) else g j)=g j) := by
  constructor
  · intro h
    have hi := h i

    cases e:g i <;> simp [e] at hi
  · intro j hj; simp [hj]

#print axioms terminal_gap
#print axioms prefix_extension
#print axioms prefix_stop
#print axioms predictor_advantage
#print axioms failed_conjunction
#print axioms sole_mismatch
end ATG.Mass3252
