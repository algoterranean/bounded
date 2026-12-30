import Std
namespace ATG.G2604
def ell (n : Nat) := if n=0 then 0 else n.log2+1
theorem ell_le_iff (n k : Nat) : ell n≤k ↔ n<2^k := by
  by_cases h:n=0
  · simp [h,ell,Nat.two_pow_pos]
  · simp only [ell,if_neg h]
    rw [← Nat.log2_lt h]
    omega
theorem ell_mono {a b : Nat} (h:a≤b) : ell a≤ell b :=
  (ell_le_iff a (ell b)).mpr (Nat.lt_of_le_of_lt h ((ell_le_iff b _).mp (by omega)))
theorem ell_pow2 (n : Nat) : ell (2^n)=n+1 := by
  simp [ell,Nat.log2_two_pow]
theorem ell_zero_iff (x : Nat) : ell x=0 ↔ x=0 := by
  constructor
  · intro h
    have hh := (ell_le_iff x 0).mp (by omega)
    simp at hh
    omega
  · intro h
    simp [h,ell]
theorem ell_add_bounds (a b : Nat) :
    max (ell a) (ell b) ≤ ell (a+b) ∧ ell (a+b) ≤ max (ell a) (ell b)+1 := by
  constructor
  · exact Nat.max_le.mpr ⟨ell_mono (by omega),ell_mono (by omega)⟩
  · let l := max (ell a) (ell b)
    have ha : a<2^l := (ell_le_iff a l).mp (Nat.le_max_left ..)
    have hb : b<2^l := (ell_le_iff b l).mp (Nat.le_max_right ..)
    apply (ell_le_iff _ _).mpr
    change a+b<2^(l+1)
    rw [Nat.pow_succ]
    omega
theorem ell_mul_upper (a b : Nat) : ell (a*b)≤ell a+ell b := by
  have ha := (ell_le_iff a (ell a)).mp (by omega)
  have hb := (ell_le_iff b (ell b)).mp (by omega)
  apply (ell_le_iff _ _).mpr
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (Nat.two_pow_pos _)
theorem ell_mul_lower (a b : Nat) (ha:0<a) (hb:0<b) :
    ell a+ell b-1 ≤ell (a*b) := by
  have ha' : ell a≠0 := by intro h; exact (Nat.ne_of_gt ha) ((ell_zero_iff a).mp h)
  have hb' : ell b≠0 := by intro h; exact (Nat.ne_of_gt hb) ((ell_zero_iff b).mp h)
  have ha2 : 2^(ell a-1)≤a := by
    apply Nat.le_of_not_gt; intro h
    have h' := (ell_le_iff a (ell a-1)).mpr (by omega)
    omega
  have hb2 : 2^(ell b-1)≤b := by
    apply Nat.le_of_not_gt; intro h
    have h' := (ell_le_iff b (ell b-1)).mpr (by omega)
    omega
  have hh := Nat.mul_le_mul ha2 hb2
  rw [← Nat.pow_add] at hh
  apply Nat.le_of_not_gt; intro h
  have hl : ell (a*b)≤(ell a-1)+(ell b-1) := by omega
  have hu := (ell_le_iff (a*b) _).mp hl
  omega
theorem ell_sub_cases (a k : Nat) :
    ell (a-k)=ell a ∨ ell (a-k)=ell a-1 ∨ ell (a-k)≤ell k+1 := by
  have h := ell_add_bounds (a-k) k
  have hmono := ell_mono (show a≤a-k+k by omega)
  have hu := ell_mono (show a-k≤a by omega)
  by_cases hc : ell a≤ell k+1
  · exact Or.inr (Or.inr (by omega))
  · have hl : ell a≤ell (a-k)+1 := by omega
    omega
theorem ell_div_bounds (a k : Nat) (hk:0<k) :
    ell a-(ell k+1)≤ell (a/k) ∧ ell (a/k)≤ell a := by
  have ha := Nat.div_add_mod a k
  have h := (ell_add_bounds (k*(a/k)) (a%k)).2
  rw [ha] at h
  have hi := ell_mul_upper k (a/k)
  have hm := ell_mono (Nat.le_of_lt (Nat.mod_lt a hk))
  exact ⟨by omega,ell_mono (Nat.div_le_self _ _)⟩
theorem ell_min (a b : Nat) : ell (min a b)=min (ell a) (ell b) := by
  by_cases h:a≤b
  · rw [Nat.min_eq_left h,Nat.min_eq_left (ell_mono h)]
  · have hb:b≤a:=by omega
    rw [Nat.min_eq_right hb,Nat.min_eq_right (ell_mono hb)]
theorem ell_max (a b : Nat) : ell (max a b)=max (ell a) (ell b) := by
  by_cases h:a≤b
  · rw [Nat.max_eq_right h,Nat.max_eq_right (ell_mono h)]
  · have hb:b≤a:=by omega
    rw [Nat.max_eq_left hb,Nat.max_eq_left (ell_mono hb)]
#print axioms ell_le_iff
#print axioms ell_add_bounds
#print axioms ell_mul_lower
#print axioms ell_sub_cases
#print axioms ell_div_bounds
end ATG.G2604
namespace ATG.G2604
theorem ell_pow2_plus_one (d : Nat) (hd:0<d) :
    ell (2^d+1)=d+1 := by
  have hp : 2≤2^d := by
    simpa using Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤d by omega)
  have hl := ell_mono (show 2^d≤2^d+1 by omega)
  rw [ell_pow2] at hl
  have hu : ell (2^d+1)≤d+1 := by
    apply (ell_le_iff _ _).mpr
    rw [Nat.pow_succ]
    omega
  omega
theorem ell_seed_two (d : Nat) (hd : 0<d) :
    ell (ell (2^(2^d)))=d+1 := by rw [ell_pow2,ell_pow2_plus_one d hd]
#print axioms ell_seed_two
end ATG.G2604
