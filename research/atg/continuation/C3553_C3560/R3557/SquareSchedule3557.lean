import Std
namespace R3557

/-- Actual compact address length and search threshold on the log scale. -/
def width (l : Nat) := 2^l
def threshold (l : Nat) := 2^(l*l)
def next (K l : Nat) := K*(l*l)

theorem squareStage (K C l : Nat) (h : C≤K) :
    threshold l ^ C ≤ width (next K l) := by
  unfold threshold width next
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm (l*l) C]
  exact Nat.mul_le_mul_right _ h

theorem squareSlack (K C l B : Nat) (h : C+1≤K)
    (hl : B≤l*l) :
    2^B * threshold l ^ C ≤ width (next K l) := by
  unfold threshold width next
  rw [← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    B + l*l*C ≤ l*l + l*l*C := Nat.add_le_add_right hl _
    _ = (C+1)*(l*l) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm C, Nat.add_comm]
    _ ≤ K*(l*l) := Nat.mul_le_mul_right _ h

theorem stageLogCap (C l dlog n t : Nat)
    (h : l*l*C≤dlog) (ht : t≤2^(threshold l^C)) :
    t≤(n+2)^(2^dlog) := by
  unfold threshold at ht
  rw [← Nat.pow_mul] at ht
  calc
    t ≤ 2^(2^(l*l*C)) := ht
    _ ≤ 2^(2^dlog) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)
    _ ≤ (n+2)^(2^dlog) := Nat.pow_le_pow_left (by omega) _

/-- Extract an actual witness-producing failure from a signed game whose
    positive replies always carry a valid witness. This is only sign logic;
    the external first-record compiler accounts for native traces separately. -/
theorem badNo {X : Type} (Yes ReplyValid ChallengeValid : X → Bool) (x : X)
    (h : Yes x = true → ReplyValid x = true)
    (failure : ¬ ((Yes x = true ∧ ReplyValid x = true) ∨ (Yes x = false ∧ ChallengeValid x = false))) :
    Yes x = false ∧ ChallengeValid x = true := by
  cases hy : Yes x <;> cases hr : ReplyValid x <;> cases hc : ChallengeValid x <;> simp_all

/-- If every accepting witness is rejected by the enumerated representation
    roster, no enumerated code can compute one. -/
theorem noSmallWitness {Code Witness : Type}
    (paid : Code → Prop) (eval : Code → Witness) (Val : Witness → Prop)
    (exhaustiveNo : ∀ c, paid c → ¬ Val (eval c))
    (w : Witness) (hw : Val w) :
    ∀ c, paid c → eval c ≠ w := by
  intro c hc he
  exact exhaustiveNo c hc (he.symm ▸ hw)

#print axioms squareStage
#print axioms squareSlack
#print axioms stageLogCap
#print axioms badNo
#print axioms noSmallWitness
end R3557
