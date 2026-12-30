import Std
namespace ATASlice2567
theorem shifted_residue_distinguishes (B M : Nat) (hm : 0<M) :
    (2*B)%M = (3*B)%M ↔ B%M=0 := by
  have h3 : 3*B = 2*B+B := by omega
  rw [h3, Nat.add_mod]
  let x := (2*B)%M
  let y := B%M
  change x = (x+y)%M ↔ y=0
  have hx : x<M := Nat.mod_lt _ hm
  have hy : y<M := Nat.mod_lt _ hm
  by_cases hsmall : x+y<M
  · rw [Nat.mod_eq_of_lt hsmall]
    omega
  · have hge : x+y≥M := by omega
    have hb : x+y-M<M := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hb]
    omega

theorem same_prime_threshold (p q a : Nat) (hp : 1<p) (_hq : 0<q) :
    (2*(p^(q-1)))%(p^a) = (3*(p^(q-1)))%(p^a) ↔ a≤q-1 := by
  have hpos : 0<p^a := Nat.pow_pos (by omega)
  rw [shifted_residue_distinguishes _ _ hpos]
  constructor
  · intro h
    by_cases hn : a≤q-1
    · exact hn
    · have hlt : p^(q-1)<p^a := Nat.pow_lt_pow_right hp (by omega)
      rw [Nat.mod_eq_of_lt hlt] at h
      have hpositive : 0<p^(q-1) := Nat.pow_pos (by omega)
      omega
  · intro h
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow p h)

def sym (b : Bool) : Nat := if b then 3 else 2

/-- Decoder uses only two known residues. Accessible small same-tensor
slice approximants transfer the hard bit, not only a rank bound. -/
theorem decoded_slice (B M : Nat) (h : (2*B)%M ≠ (3*B)%M)
    (b : Bool) (r : Nat) (hr : r = (sym b*B)%M) :
    decide (r=(3*B)%M) = b := by
  cases b
  · simp [sym] at hr
    simp [hr, h]
  · simp [sym] at hr
    simp [hr]

#print axioms shifted_residue_distinguishes
#print axioms same_prime_threshold
#print axioms decoded_slice
end ATASlice2567
