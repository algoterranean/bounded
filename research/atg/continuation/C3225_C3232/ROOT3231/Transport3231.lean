import Std
namespace ROOT3231
theorem le_pow_succ (B m : Nat) (hb : 2≤B) : m+1≤B^(m+1) := by
  induction m with
  | zero => simpa using (show 1≤B by omega)
  | succ m ih =>
    have h : 2*(m+1)≤ B^(m+1)*B := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul ih hb
    rw [Nat.pow_succ]
    omega

/-- Bound the actual polynomial wrapper time, not the nominal clock
    history size. All exponents here refer only to the proved inequality. -/
theorem clock_shift (B m t a d c b : Nat) (hb : 2≤B)
    (ht:t≤B^(a*d)) :
    c*(m+B+t)^b ≤ B^(c+1+(m+a*d+3)*b) := by
  have hb0 : 0<B := by omega
  have hm : m ≤ B^(m+a*d+1) :=
    Nat.le_trans (by omega : m≤m+1) (Nat.le_trans (le_pow_succ B m hb)
      (Nat.pow_le_pow_right hb0 (by omega)))
  have hB : B≤B^(m+a*d+1) := by
    simpa only [Nat.pow_one] using
      (Nat.pow_le_pow_right hb0 (show 1≤m+a*d+1 by omega))
  have hT : t≤B^(m+a*d+1) := Nat.le_trans ht (Nat.pow_le_pow_right hb0 (by omega))
  have h3 : 3 ≤ B^2 := Nat.le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_left hb 2)
  have hsum : m+B+t ≤ B^(m+a*d+3) := by
    have h : m+B+t≤3*B^(m+a*d+1) := by omega
    have h' := Nat.mul_le_mul_right (B^(m+a*d+1)) h3
    rw [Nat.mul_comm (B^2), ← Nat.pow_add] at h'
    exact Nat.le_trans h (by simpa [Nat.add_assoc] using h')
  have hc : c≤B^(c+1) := Nat.le_trans (by omega : c≤c+1) (le_pow_succ B c hb)
  calc
    c*(m+B+t)^b ≤ B^(c+1)*(B^(m+a*d+3))^b := Nat.mul_le_mul hc (Nat.pow_le_pow_left hsum b)
    _ = _ := by rw [←Nat.pow_mul, ←Nat.pow_add]

/-- When the reduction has a clean native transducer and the target
    table is directly composed, the degree shift is independent of code size. -/
theorem direct_clock_shift (B p t a b d : Nat) (hb : 2≤B)
    (hp:p≤B^b) (ht:t≤B^(a*d)) :
    p+t ≤ B^(a*d+b+1) := by
  have hb0 : 0<B:=by omega
  have h1 : p ≤ B^(a*d+b) := Nat.le_trans hp (Nat.pow_le_pow_right hb0 (by omega))
  have h2 : t ≤ B^(a*d+b) := Nat.le_trans ht (Nat.pow_le_pow_right hb0 (by omega))
  rw [Nat.pow_succ]
  have h3 : p+t≤2*B^(a*d+b):=by omega
  exact Nat.le_trans h3 (by rw [Nat.mul_comm 2];exact Nat.mul_le_mul_left _ hb)

variable {X Y WX WY : Type}
variable (VX : X → WX → Prop) (VY : Y → WY → Prop)
variable (f:X→Y) (up:X→WX→WY) (down:X→WY→WX)

theorem witness_iff
    (hup:∀ x w,VX x w→VY (f x) (up x w))
    (hdn:∀ x v,VY (f x) v→VX x (down x v)) (x:X) :
    (∃ w,VX x w) ↔ (∃ v,VY (f x) v) := by
  constructor
  · rintro ⟨w,hw⟩;exact ⟨up x w,hup x w hw⟩
  · rintro ⟨v,hv⟩;exact ⟨down x v,hdn x v hv⟩

theorem signed_reply
    (hup:∀ x w,VX x w→VY (f x) (up x w))
    (hdn:∀ x v,VY (f x) v→VX x (down x v))
    (x:X) (w:WX) (v:WY) (b:Bool)
    (h:if b then VY (f x) v else ¬VY (f x) (up x w)) :
    if b then VX x (down x v) else ¬VX x w := by
  cases b
  · exact fun hw=>h (hup x w hw)
  · exact hdn x v h

/-- Standard first-order step: a uniform code/degree is chosen before
    inputs, and a transport may consume each actual supplied record. -/
theorem decision_transport {E U Z Z' : Type}
    (QX:E→U→X→WX→Z→Prop) (QY:E→U→Y→WY→Z'→Prop)
    (comp:E→E) (shift:E→U→U)
    (transport:E→U→X→Z'→Z)
    (h:∀ e u x w z,QY e u (f x) (up x w) z →
      QX (comp e) (shift e u) x w (transport e u x z)) :
    (∃ e u,∀ y v,∃ z,QY e u y v z) →
      (∃ e u,∀ x w,∃ z,QX e u x w z) := by
  rintro ⟨e,u,hu⟩
  refine ⟨comp e,shift e u,?_⟩
  intro x w
  obtain ⟨z,hz⟩ := hu (f x) (up x w)
  exact ⟨transport e u x z,h e u x w z hz⟩

#print axioms clock_shift
#print axioms direct_clock_shift
#print axioms witness_iff
#print axioms signed_reply
#print axioms decision_transport
end ROOT3231
