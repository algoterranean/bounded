import GradeForcing2516
namespace ATG.PA2524
open ATG.PA2516

theorem levels_sq_next (b k : Nat) (hb : 2≤b) (hk : 1≤k) :
    levels b k * levels b k ≤ levels (b+1) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k
      exact Nat.le_of_eq (H_succ b).symm
    · have prev := ih (by omega)
      have htwo := levels_ge2 hb k
      have hsq : levels b k + 1≤levels b k*levels b k := by
        have hm := Nat.mul_le_mul_left (levels b k) htwo
        omega
      have h := H_mono (Nat.le_trans hsq prev)
      rw [H_succ] at h
      exact h

/-- If the source grade exponent x² is available at the next seed,
any fixed polynomial increase of the target bit length fits it. -/
theorem polynomial_bits_fit {x y C : Nat}
    (hx : 2≤x) (hc : 2*C≤x) (hy : x*x≤y) :
    (2^x+3)^C≤2^y := by
  have hp : 2^x+3≤2^(x+2) := by
    rw [Nat.pow_add]
    have hp0 : 1≤2^x := Nat.one_le_pow _ _ (by decide)
    omega
  have hcx : (x+2)*C≤x*x := by
    have h1 : x+2≤2*x := by omega
    calc
      (x+2)*C ≤ (2*x)*C := Nat.mul_le_mul_right C h1
      _ = x*(2*C) := by ac_rfl
      _ ≤ x*x := Nat.mul_le_mul_left x hc
  have hm := Nat.pow_le_pow_left hp C
  rw [← Nat.pow_mul] at hm
  exact Nat.le_trans hm (Nat.pow_le_pow_right (by decide) (Nat.le_trans hcx hy))

/-- Exact finite-grade input transport: one extra H-iteration absorbs a
fixed polynomial bit-length compiler, under the explicit seed/code bound. -/
theorem one_more_grade {a a' k C : Nat}
    (ha : 3≤a) (hk : 1≤k)
    (hcode : a'≤H (a-1))
    (hC : 2*C≤levels (a-1) k) :
    (2^(levels a' (k-1))+3)^C ≤ 2^(levels a k) := by
  have h1 : levels a' (k-1)≤levels (a-1) k := by
    -- shift an iteration from the seed to the grade index
    have shift : ∀ j, levels (H (a-1)) j=levels (a-1) (j+1) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => simp only [levels,ih]
    have seed_mono : ∀ j, levels a' j≤levels (H (a-1)) j := by
      intro j
      induction j with
      | zero => exact hcode
      | succ j ih => exact H_mono ih
    have hs:=seed_mono (k-1)
    rw [shift] at hs
    have he : k-1+1=k := by omega
    rwa [he] at hs
  have hs := levels_sq_next (a-1) k (by omega) hk
  have he : a-1+1=a := by omega
  rw [he] at hs
  have hb := levels_ge2 (show 2≤a-1 by omega) k
  exact Nat.le_trans (Nat.pow_le_pow_left
    (show 2^(levels a' (k-1))+3≤2^(levels (a-1) k)+3 by
      have hm := Nat.pow_le_pow_right (by decide : 0<2) h1
      omega) C)
    (polynomial_bits_fit hb hC hs)

/-- Abstract universal portfolio admission: the same candidate works
at every length of a whole interval, not a new one for each query. -/
theorem robust_admission {Q : Type} {C : Nat→Q→Prop}
    {h bound : Nat→Nat} {querySize : Q→Nat}
    {s L U cap idx : Nat}
    (hadmit : idx≤s) (hcutoff : ∀ n, L≤n→s≤h n)
    (hbound : ∀ n, n≤U→bound n≤cap)
    (prefOk : ∀ q, querySize q≤cap→C idx q) :
    ∀ n, L≤n→n≤U→∃ i≤h n, ∀ q, querySize q≤bound n→C i q := by
  intro n hl hu
  exact ⟨idx,Nat.le_trans hadmit (hcutoff n hl),
    fun q hq => prefOk q (Nat.le_trans hq (hbound n hu))⟩

/-- If any complete admitted candidate would contradict a hard length,
then every candidate in the initial menu has a genuine prefOk failure. -/
theorem syndetic_failure {Q : Type} {C : Nat→Q→Prop}
    {h bound : Nat→Nat} {querySize : Q→Nat}
    {s L U cap : Nat}
    (hcutoff : ∀ n, L≤n→s≤h n)
    (hbound : ∀ n, n≤U→bound n≤cap)
    (hard : ∃ n, L≤n ∧ n≤U ∧
      ¬ (∃ i≤h n, ∀ q,querySize q≤bound n→C i q)) :
    ∀ i≤s, ∃ q,querySize q≤cap ∧ ¬C i q := by
  classical
  intro i hi
  by_cases hbad : ∃ q,querySize q≤cap ∧ ¬C i q
  · exact hbad
  · have prefOk : ∀ q,querySize q≤cap→C i q := by
      intro q hq
      by_cases h : C i q
      · exact h
      · exact False.elim (hbad ⟨q,hq,h⟩)
    obtain ⟨n,hl,hu,hn⟩ := hard
    exact False.elim (hn (robust_admission hi hcutoff hbound prefOk n hl hu))

#print axioms levels_sq_next
#print axioms polynomial_bits_fit
#print axioms one_more_grade
#print axioms robust_admission
#print axioms syndetic_failure
end ATG.PA2524
