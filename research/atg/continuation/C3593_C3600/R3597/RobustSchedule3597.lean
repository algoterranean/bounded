import Std
namespace R3597

def stage (s K j : Nat) := s^(K^j)
theorem chainStep (s K j : Nat) :
    stage s K (j+1) = (stage s K j)^K := by
  unfold stage
  rw [Nat.pow_succ,Nat.pow_mul]

theorem inWindow (s K j r : Nat) (hs : 1≤s) (hK : 1≤K) (hj : j≤r) :
    s≤stage s K j ∧ stage s K j≤s^(K^r) := by
  unfold stage
  constructor
  · have hp : 1≤K^j := Nat.pow_pos (by omega)
    simpa using Nat.pow_le_pow_right hs hp
  · exact Nat.pow_le_pow_right hs (Nat.pow_le_pow_right hK hj)

theorem paidChain (s K r A h L n t : Nat)
    (hs : s≤2^h) (hb : h*(K^r*A)≤L)
    (ht : t≤2^((stage s K r)^A)) :
    t≤(n+2)^(2^L) := by
  have hm : (stage s K r)^A ≤ 2^L := by
    unfold stage
    rw [← Nat.pow_mul]
    calc
      s^(K^r*A) ≤ (2^h)^(K^r*A) := Nat.pow_le_pow_left hs _
      _ = 2^(h*(K^r*A)) := (Nat.pow_mul 2 h _).symm
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hb
  exact Nat.le_trans ht (Nat.le_trans (Nat.pow_le_pow_right (by decide) hm)
    (Nat.pow_le_pow_left (by omega) _))

def logStage (p C j : Nat) := 2^(p^(C^j))

theorem logPay (p C j A : Nat) (hp : 1≤p) (hA : A≤C) :
    2^((p^(C^j))^A) ≤ logStage p C (j+1) := by
  unfold logStage
  rw [← Nat.pow_mul, Nat.pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.pow_le_pow_right hp (Nat.mul_le_mul_left _ hA)

/-- Pattern counterexample: a required lower square-log step leaves
    the ordinary power window when p>j. -/
theorem leavesPowerWindow (p j x : Nat) (hj : j<p) (hx : 2^(p*p)≤x) :
    2^(p*j)<x := by
  have hh : p*j<p*p := Nat.mul_lt_mul_of_pos_left hj (by omega)
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hh) hx

/-- And the next widely separated window starts after even 2^m. -/
theorem gapTooLarge (p j pnext m x : Nat)
    (hm : m≤2^(p*j)) (hg : 2^(p*j)<pnext) (hx:2^pnext≤x) :
    2^m<x := by
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide)
    (Nat.lt_of_le_of_lt hm hg)) hx

#print axioms chainStep
#print axioms inWindow
#print axioms paidChain
#print axioms logPay
#print axioms leavesPowerWindow
#print axioms gapTooLarge
end R3597
