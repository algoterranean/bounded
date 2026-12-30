import Std
namespace ATG.NativeCost2922

theorem pow_ge_time (base d t : Nat) (hb : 2≤base) (ht : t≤d) :
    t≤base^d := by
  have h : ∀ k : Nat, k+1≤base^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ]
      have h1 := Nat.mul_le_mul_right base ih
      have h2 := Nat.mul_le_mul_left (k+1) hb
      omega
  have hd := h d
  omega

-- Literal historical packed clock size d+1 rows, each t+1 one-hot bits,
-- plus the terminal marker. Choose one common d=q+1 for all t≤q.
theorem common_clock_cost (q t : Nat) (h : t≤q) :
    (q+2)*(t+1)+1 ≤ (q+2)*(q+2)+1 := by
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  omega

def traceCost (q stateWidth n t : Nat) : Nat :=
  (q+2)*stateWidth+(t+1)*(q+2+n+2+15*(t+1))+1

theorem trace_cost (q stateWidth n t B : Nat)
    (hq : q≤B) (hw : stateWidth≤B+2) (hn : n≤B) (ht : t≤B) :
    traceCost q stateWidth n t ≤ 20*(B+2)*(B+2)+1 := by
  let S := B+2
  have hqa : q+2≤S := by dsimp [S]; omega
  have hna : n+2≤S := by dsimp [S]; omega
  have hta : t+1≤S := by dsimp [S]; omega
  have hwS : stateWidth≤S := hw
  have h1 := Nat.mul_le_mul hqa hwS
  have h2 : q+2+n+2+15*(t+1) ≤ 17*S := by omega
  have h3 := Nat.mul_le_mul hta h2
  have h4 : S*S+S*(17*S) ≤ 20*S*S := by
    have e : S*(17*S)=17*(S*S) := by rw [Nat.mul_left_comm S 17 S]
    rw [e,Nat.mul_assoc]
    omega
  unfold traceCost
  change (q+2)*stateWidth+(t+1)*(q+2+n+2+15*(t+1))+1 ≤ 20*S*S+1
  omega

-- q states; each physical row has one destination field and eleven
-- 2-bit actions; exactly 972 scan combinations per state.
def codeCost (q sw : Nat) : Nat := q+2+972*q*(sw+22)
theorem code_cost (q sw : Nat) (h : sw≤q+2) :
    codeCost q sw ≤ 973*(q+24)*(q+24) := by
  have h1 : 972*q ≤ 972*(q+24) := Nat.mul_le_mul_left _ (by omega)
  have h2 : sw+22≤q+24 := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : q+2≤(q+24)*(q+24) := by
    have z := Nat.mul_le_mul_left (q+24) (show 1≤q+24 by omega)
    simp at z
    omega
  unfold codeCost
  have e : 973*(q+24)*(q+24)=972*(q+24)*(q+24)+(q+24)*(q+24) := by
    rw [Nat.mul_assoc,Nat.mul_assoc 972]
    have e1 := Nat.add_mul 972 1 ((q+24)*(q+24))
    simpa using e1
  rw [e]
  omega

#print axioms pow_ge_time
#print axioms common_clock_cost
#print axioms trace_cost
#print axioms code_cost
end ATG.NativeCost2922
