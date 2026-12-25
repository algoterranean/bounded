import PaperIVSeries1077Hankel

namespace ATG.PaperIVSeries1077

open Matrix

/-- Every entry of the literal dense cyclic transition is 0 or 1. -/
noncomputable def cycleTransition (q : Nat) : Matrix (Fin q) (Fin q) F₂ :=
  fun i j => if (i.val+1)%q = j.val then 1 else 0

noncomputable def cycleRow (q n : Nat) : Matrix (Fin 1) (Fin q) F₂ :=
  fun _ j => if j.val = n%q then 1 else 0

noncomputable def cycleLabels (q : Nat) (label : Fin q → F₂) :
    Matrix (Fin q) (Fin 1) F₂ :=
  fun i _ => label i

theorem cycleRow_step (q : Nat) (hq : 0 < q) (n : Nat) :
    cycleRow q n * cycleTransition q = cycleRow q (n+1) := by
  ext i j
  let s : Fin q := ⟨n%q,Nat.mod_lt _ hq⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single s]
  · unfold cycleRow cycleTransition
    simp only [s,if_pos,one_mul]
    have hm : (n%q+1)%q = (n+1)%q := Nat.mod_add_mod n q 1
    rw [hm]
    simp only [eq_comm]
  · intro t ht hne
    have hh : t.val ≠ n%q := by
      intro he
      exact hne (Fin.ext he)
    simp [cycleRow,hh]
  · simp

theorem cycleRow_power (q : Nat) (hq : 0 < q) (n : Nat) :
    cycleRow q 0 * cycleTransition q ^ n = cycleRow q n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ,← Matrix.mul_assoc,ih,cycleRow_step q hq n]

theorem cycleRow_label (q : Nat) (hq : 0 < q) (n : Nat)
    (label : Fin q → F₂) :
    (cycleRow q n * cycleLabels q label) 0 0 =
      label ⟨n%q,Nat.mod_lt _ hq⟩ := by
  let s : Fin q := ⟨n%q,Nat.mod_lt _ hq⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single s]
  · simp [cycleRow,cycleLabels,s]
  · intro t ht hne
    have hh : t.val ≠ n%q := by
      intro he
      exact hne (Fin.ext he)
    simp [cycleRow,hh]
  · simp

/-- All actual stationary contractions of the cycle equal the designated
period table at the exact residue. This is the E945 model's explicit matrix,
not a hypothetical realization theorem. -/
theorem cycle_stationary_exact (q : Nat) (hq : 0 < q) (n : Nat)
    (label : Fin q → F₂) :
    stationary (cycleRow q 0) (cycleTransition q) (cycleLabels q label) n =
      label ⟨n%q,Nat.mod_lt _ hq⟩ := by
  rw [stationary,cycleRow_power q hq n,cycleRow_label q hq n]

/-- The ordinary rational lower-mechanical word using exact integer
division. -/
def ratWord (p q n : Nat) : Nat :=
  ((n+1)*p)/q - (n*p)/q

theorem ratWord_periodic (p q n : Nat) (hq : 0 < q) :
    ratWord p q (n+q) = ratWord p q n := by
  unfold ratWord
  have h1 : (n+q+1)*p = (n+1)*p + q*p := by ring
  have h2 : (n+q)*p = n*p + q*p := by ring
  rw [h1,h2,Nat.add_mul_div_left _ _ hq,Nat.add_mul_div_left _ _ hq]
  omega

theorem ratWord_mod (p q n : Nat) (hq : 0 < q) :
    ratWord p q n = ratWord p q (n%q) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < q
    · rw [Nat.mod_eq_of_lt hn]
    · have hsub : n = n-q+q := by omega
      calc
        ratWord p q n = ratWord p q (n-q) := by
          conv_lhs => rw [hsub]
          exact ratWord_periodic p q (n-q) hq
        _ = ratWord p q ((n-q)%q) := ih _ (by omega)
        _ = ratWord p q (n%q) := by
          congr 1
          conv_rhs => rw [hsub]
          rw [Nat.add_mod_right]

/-- Exact rational mechanical word is emitted by the literal cyclic
matrix and its genuine rational period labels. -/
theorem rational_cycle_exact (p q n : Nat) (hq : 0 < q) :
    stationary (cycleRow q 0) (cycleTransition q)
      (cycleLabels q (fun i => (ratWord p q i.val : F₂))) n =
       (ratWord p q n : F₂) := by
  rw [cycle_stationary_exact q hq n]
  simp only
  rw [← ratWord_mod p q n hq]

/-- For an ordinary slope 0≤p/q≤1, every rational word label is a bit. -/
theorem ratWord_bit (p q n : Nat) (hq : 0 < q) (hp : p ≤ q) :
    ratWord p q n ≤ 1 := by
  unfold ratWord
  have hle : (n+1)*p ≤ n*p+q := by
    rw [Nat.add_mul,one_mul]
    omega
  have hd : ((n+1)*p)/q ≤ (n*p+q)/q := Nat.div_le_div_right hle
  have he : (n*p+q)/q = (n*p)/q+1 := by
    simpa only [Nat.mul_one] using (Nat.add_mul_div_left (n*p) 1 hq)
  rw [he] at hd
  omega

/-- The finite horizon theorem combines the literal rational-cycle
matrix with the actual selected Hankel factor. It requires only the
displayed finite horizon agreement, not an assumed rank statement.
The irrational-to-rational approximation proving that agreement remains
a separate analytic/arithmetic obligation. -/
theorem rational_horizon_no_inverse (p q H : Nat) (hq : 0 < q)
    (s : Nat → F₂) (h : ∀ n ≤ H, s n = (ratWord p q n : F₂))
    (r c : Fin (q+1) → Nat) (hindices : ∀ i j, r i + c j ≤ H)
    (K : Matrix (Fin (q+1)) (Fin (q+1)) F₂) :
    K*(Matrix.of fun i j => s (r i+c j) : Matrix (Fin (q+1)) (Fin (q+1)) F₂) ≠ 1 := by
  apply selected_hankel_no_left_inverse (cycleRow q 0) (cycleTransition q)
    (cycleLabels q (fun i => (ratWord p q i.val : F₂))) r c s
  intro i j
  rw [h _ (hindices i j),rational_cycle_exact p q _ hq]

end ATG.PaperIVSeries1077
