import Mathlib.Data.Nat.ModEq
namespace RootColor3020

theorem quotient_unique {N x q q' : Nat} (hN : 0<N)
    (ha : x*x=N*q+1) (hb : x*x=N*q'+1) : q=q' := by
  apply Nat.mul_left_cancel hN
  omega

/-- The arithmetic behind low-column RUP uniqueness: toggling just the
    next quotient bit toggles the truncated product plus one. -/
theorem odd_toggle_remainder {N m a : Nat} (hN : N%2=1) (hm : 0<m) :
    (N*a+1)%(2*m) ≠ (N*(a+m)+1)%(2*m) := by
  intro h
  have hl : N*a+1 ≤ N*(a+m)+1 := by rw [Nat.mul_add]; omega
  have h' : N*a+1 ≡ N*(a+m)+1 [MOD 2*m] := h
  have hd := (Nat.modEq_iff_dvd' hl).mp h'
  have he : N*(a+m)+1-(N*a+1)=N*m := by rw [Nat.mul_add]; omega
  rw [he] at hd
  obtain ⟨k,hk⟩ := hd
  have hc : m*N=m*(2*k) := by
    calc
      m*N=N*m := Nat.mul_comm _ _
      _ = (2*m)*k := hk
      _ = m*(2*k) := by ac_rfl
  have hn := Nat.mul_left_cancel hm hc
  omega

/-- Deterministic gate suffix preserves uniqueness of the original
    inputs; arbitrary gate functions may be nonlinear. -/
def wireTrace (ops : List (List Bool → Bool)) (input : List Bool) : List Bool :=
  ops.foldl (fun xs f => xs ++ [f xs]) input

theorem unique_trace (ops : List (List Bool → Bool)) (a b : List Bool)
    (h : a=b) : wireTrace ops a=wireTrace ops b := by rw [h]

theorem full_assignment_unique {N x y q q' : Nat} (hN : 0<N)
    (ha : x*x=N*q+1) (hb : y*y=N*q'+1) (hxy : x=y) :
    (x,q)=(y,q') := by
  subst y
  have hq := quotient_unique hN ha hb
  cases hq
  rfl

#print axioms quotient_unique
#print axioms odd_toggle_remainder
#print axioms unique_trace
#print axioms full_assignment_unique
end RootColor3020
