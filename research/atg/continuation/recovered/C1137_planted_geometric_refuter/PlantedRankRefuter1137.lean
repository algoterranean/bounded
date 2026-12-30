import Lean
namespace PlantedRankRefuter1137

-- Two distinct nonzero Boolean vectors have a 2×2 minor ±1.
-- In particular the selected minor is invertible modulo every q≥2.
theorem boolean_pivot_pair {I : Type} (x y : I → Bool)
    (hx : ∃ i, x i = true) (hy : ∃ i, y i = true)
    (hne : x ≠ y) :
    ∃ i j, (x i && y j) ≠ (x j && y i) := by
  classical
  obtain ⟨i,hi⟩ := hx
  cases h : y i with
  | false =>
    obtain ⟨j,hj⟩ := hy
    exact ⟨i,j,by simp [hi,h,hj]⟩
  | true =>
    have hd : ∃ j, x j ≠ y j := by
      apply Classical.byContradiction
      intro hn
      apply hne
      funext j
      apply Classical.byContradiction
      intro hj
      exact hn ⟨j,hj⟩
    obtain ⟨j,hj⟩ := hd
    refine ⟨i,j,?_⟩
    simpa [hi,h,ne_comm] using hj

theorem pivot_distinct {I : Type} (x y : I → Bool) (i j : I)
    (h : (x i && y j) ≠ (x j && y i)) : i ≠ j := by
  intro he
  subst j
  exact h rfl

def bitNat (b : Bool) : Nat := if b then 1 else 0

theorem pivot_minor_abs_one {I : Type} (x y : I → Bool) (i j : I)
    (h : (x i && y j) ≠ (x j && y i)) :
    bitNat (x i)*bitNat (y j) + 1 = bitNat (x j)*bitNat (y i) ∨
    bitNat (x j)*bitNat (y i) + 1 = bitNat (x i)*bitNat (y j) := by
  cases hx : x i <;> cases hy : y i <;> cases hxj : x j <;>
      cases hyj : y j <;> simp [bitNat,hx,hy,hxj,hyj] at h ⊢

-- Exact second moment count after clearing the denominator.
-- Pairwise independence gives E C² = N/R + N(N-1)/R².
theorem second_moment_numerator (N R : Nat) (hN : 1 ≤ N) (hR : 1 ≤ R) :
    N*R + N*(N-1) = N*N + N*(R-1) := by
  have hn : N-1+1 = N := by omega
  have hr : R-1+1 = R := by omega
  calc
    N*R + N*(N-1) = N*(R-1)+N + N*(N-1) := by
      conv => lhs; rw [←hr,Nat.mul_add,Nat.mul_one]
    _ = N*(N-1)+N + N*(R-1) := by ac_rfl
    _ = N*N + N*(R-1) := by
      have hs : N*(N-1)+N=N*N := by
        calc
          N*(N-1)+N = N*(N-1)+N*1 := by simp
          _ = N*(N-1+1) := by rw [Nat.mul_add]
          _ = N*N := by rw [hn]
      rw [hs]

theorem variance_scaled (N R : Nat) (hN : 1 ≤ N) (hR : 1 ≤ R) :
    N*R + N*(N-1) - N*N = N*(R-1) := by
  rw [second_moment_numerator N R hN hR]
  omega

theorem mean_large (N R lam : Nat)
    (h : R*(2^(2*lam)) ≤ N) :
    R*(2^lam)*(2^lam) ≤ N := by
  have he : R*(2^lam)*(2^lam)=R*(2^(2*lam)) := by
    rw [show 2*lam=lam+lam by omega,Nat.pow_add]
    ac_rfl
  rwa [he]

-- A row planted with binary z has normalized outer-product witness.
def outer (q : Nat) (v : Nat → Nat) (i j : Nat) : Nat := v i * v j % q

theorem outer_symmetric (q : Nat) (v : Nat → Nat) (i j : Nat) :
    outer q v i j = outer q v j i := by simp [outer,Nat.mul_comm]

theorem outer_anchor (q : Nat) (v : Nat → Nat) (hv : v 0 = 1) (hq : 1 < q) :
    outer q v 0 0 = 1 := by simp [outer,hv,Nat.mod_eq_of_lt hq]

theorem outer_chart_read (q : Nat) (v : Nat → Nat) (i : Nat)
    (hv : v 0 = 1) (hi : v i < q) :
    outer q v 0 i = v i := by simp [outer,hv,Nat.mod_eq_of_lt hi]

theorem binary_square (q : Nat) (b : Bool) (hq : 1 < q) :
    bitNat b * bitNat b % q = bitNat b := by
  cases b <;> simp [bitNat,Nat.mod_eq_of_lt hq]

theorem norm_binary_bound (xs : List Bool) :
    (xs.map bitNat).sum ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x <;> simp [bitNat] <;> omega

-- Random permutation transcript stage: at most q+1 new pairs
-- (q queries and one verification of the guessed preimage).
def stages (K q : Nat) : Nat := K / (2*(q+1))

theorem exposed_half (K q i a : Nat) (hi : i ≤ stages K q)
    (ha : a ≤ i*(q+1)) : 2*a ≤ K := by
  have hx := Nat.mul_le_mul_right (2*(q+1)) hi
  have hy : stages K q * (2*(q+1)) ≤ K := by
    unfold stages; exact Nat.div_mul_le_self _ _
  have hz : 2*(i*(q+1))=i*(2*(q+1)) := by ac_rfl
  have hz2 := Nat.mul_le_mul_left 2 ha
  rw [hz] at hz2
  exact Nat.le_trans hz2 (Nat.le_trans hx hy)

theorem success_fraction_half (K q a : Nat)
    (hK : 4*(q+1) ≤ K) (ha : 2*a ≤ K) :
    2*(q+1) ≤ K-a := by omega

theorem enough_stages (K q m : Nat)
    (h : (3*m+2)*(2*(q+1)) ≤ K) :
    3*m+2 ≤ stages K q := by
  unfold stages
  exact (Nat.le_div_iff_mul_le (by omega)).2 h

theorem union_bound_exponent (m r : Nat) (h : 3*m+2 ≤ r) :
    2^(m+1)*2^(2*m+1) ≤ 2^r := by
  rw [←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

-- If b is a ceiling binary logarithm then enumerating 2^(C*b)
-- planted permutation-domain witnesses is polynomial in m.
theorem enumeration_budget (m b C : Nat) (h : 2^b ≤ 2*(m+2)) :
    2^(b*C) ≤ (2*(m+2))^C := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left h C

-- Uniform simulation size when formula length is <= code-size scale.
theorem simulation_bound (L m s c : Nat) (hm : L ≤ m) (hs : 1 ≤ s) :
    (m+L+(L+2)^s+2)^c ≤ (m+2)^((s+2)*c) := by
  have hpow : (L+2)^s≤(m+2)^s := Nat.pow_le_pow_left (by omega) _
  have hbase : m+2≤(m+2)^s := by simpa using Nat.pow_le_pow_right (by omega : 1≤m+2) hs
  have h1 : m+L+(L+2)^s+2≤3*(m+2)^s := by omega
  have h2 : 3≤(m+2)^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    have hx := Nat.mul_le_mul (show 2≤m+2 by omega) (show 2≤m+2 by omega)
    omega
  have h3 : 3*(m+2)^s≤(m+2)^(s+2) := by
    rw [Nat.pow_add,Nat.mul_comm ((m+2)^s) ((m+2)^2)]
    exact Nat.mul_le_mul_right _ h2
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_trans h1 h3) c

#print axioms boolean_pivot_pair
#print axioms pivot_distinct
#print axioms pivot_minor_abs_one
#print axioms second_moment_numerator
#print axioms variance_scaled
#print axioms mean_large
#print axioms outer_symmetric
#print axioms outer_anchor
#print axioms outer_chart_read
#print axioms binary_square
#print axioms norm_binary_bound
#print axioms exposed_half
#print axioms success_fraction_half
#print axioms enough_stages
#print axioms union_bound_exponent
#print axioms enumeration_budget
#print axioms simulation_bound
end PlantedRankRefuter1137
