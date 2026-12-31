import Std
namespace Tradeoff3413

/-- Independence of the two isolations multiplies their lower bounds. -/
theorem joint_mass {a b denA denB : Nat}
    (ha : 23*denA ≤ 256*a) (hb : denB ≤ 8*b) :
    23*denA*denB ≤ 2048*a*b := by
  have h := Nat.mul_le_mul ha hb
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- The uniform correct-encoding mass bound survives an additional
witness-hash index field and polynomial repetition factor. -/
theorem repeated_domination {bad total pad reps frame need : Nat}
    (hp : bad*pad ≤ total)
    (hfit : reps*frame*need ≤ pad) :
    bad*reps*frame*need ≤ total := by
  have h := Nat.mul_le_mul_left bad hfit
  calc
    bad*reps*frame*need = bad*(reps*frame*need) := by simp [Nat.mul_assoc]
    _ ≤ bad*pad := h
    _ ≤ total := hp

/-- A single globally surviving sampler seed fixes the input, and a
unique isolated accepted witness makes all bit queries coherent. -/
theorem coherent {R W Y : Type} {seed : R → Prop} {f : R → Y}
    {val : Y → W → Prop} {iso : W → Prop}
    {r0 : R} {w0 : W}
    (hseed : ∀ r, seed r → r=r0)
    (hw : ∀ w, val (f r0) w → iso w → w=w0)
    {r : R} {w : W}
    (hr : seed r) (hv : val (f r) w) (hi : iso w) :
    f r=f r0 ∧ w=w0 := by
  have he := hseed r hr
  subst r
  exact ⟨rfl,hw w hv hi⟩

/-- Inverse integer-power scale has bounded rounding overhead. -/
theorem inverse_power_upper {u L t : Nat} (hu : 1≤u)
    (h : L < (u+1)^t) : L ≤ 2^t*u^t := by
  have h2 : u+1≤2*u := by omega
  have hh := Nat.pow_le_pow_left h2 t
  rw [Nat.mul_pow] at hh
  exact Nat.le_trans (Nat.le_of_lt h) hh

/-- A fixed teacher/compiler polynomial cost in hard length fits
one additional logarithmic comparator degree at large scale. -/
theorem qp_budget {u L t C : Nat} (hu : 1≤u)
    (hL : L < (u+1)^t) (hC : C*2^t ≤ u) : C*L ≤ u^(t+1) := by
  have h1 := Nat.mul_le_mul_left C (inverse_power_upper hu hL)
  have h2 := Nat.mul_le_mul_right (u^t) hC
  rw [Nat.mul_assoc] at h2
  -- normalize using commutativity
  rw [Nat.pow_succ]
  exact Nat.le_trans h1 (by simpa [Nat.mul_assoc, Nat.mul_comm,Nat.mul_left_comm] using h2)

#print axioms joint_mass
#print axioms repeated_domination
#print axioms coherent
#print axioms inverse_power_upper
#print axioms qp_budget
end Tradeoff3413
