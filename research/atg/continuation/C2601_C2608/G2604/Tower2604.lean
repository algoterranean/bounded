import Normalize2604
namespace ATG.G2604
def tower (x : Nat) : Nat→Nat
  | 0 => x
  | k+1 => 2^(tower x k)
theorem two_pow_ge (n : Nat) : n≤2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have h:=Nat.two_pow_pos n
    omega
theorem tower_step (x k : Nat) : tower x k≤tower x (k+1) := two_pow_ge _
theorem tower_mono (x : Nat) {j k : Nat} (h : j≤k) : tower x j≤tower x k := by
  induction k with
  | zero =>
    have he:j=0:=by omega
    simp [he]
  | succ k ih =>
    by_cases he:j=k+1
    · simp [he]
    · exact Nat.le_trans (ih (by omega)) (tower_step x k)
theorem tower_strict (x k : Nat) : tower x k<tower x (k+1) := by
  have hh : ∀ n : Nat, n<2^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.pow_succ]; omega
  exact hh _
theorem square_pow (m : Nat) (hm : 4≤m) : m*m≤2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hh : m=3
    · subst m; decide
    have h4 : 4≤m := by omega
    have hi:=ih h4
    have hmul : 4*m≤m*m := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left m h4
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ,Nat.mul_succ]
    omega
theorem tower_pair (x i j a b : Nat) (hx:4≤x)
    (ha:a≤tower x i) (hb:b≤tower x j) :
    a+b≤tower x (max i j+1) ∧ a*b≤tower x (max i j+1) := by
  let m:=tower x (max i j)
  have hmx : 4≤m := Nat.le_trans hx (tower_mono x (Nat.zero_le _))
  have ha' : a≤m := Nat.le_trans ha (tower_mono x (Nat.le_max_left ..))
  have hb' : b≤m := Nat.le_trans hb (tower_mono x (Nat.le_max_right ..))
  have hsq := square_pow m hmx
  have h2m : 2*m≤m*m := by simpa using Nat.mul_le_mul_right m (show 2≤m by omega)
  exact ⟨by change a+b≤2^m;omega,Nat.le_trans (Nat.mul_le_mul ha' hb') hsq⟩
theorem ell_le_self (x : Nat) : ell x≤x :=
  (ell_le_iff x x).mpr (by
    induction x with
    | zero => simp
    | succ x ih => rw [Nat.pow_succ];omega)
theorem levels_bound (x j : Nat) : levels x j≤x := by
  induction j with
  | zero => exact Nat.le_refl x
  | succ j ih => exact Nat.le_trans (ell_le_self _) ih
/-- Uniform bound for fixed syntax and variable family bounded by height k0. -/
theorem core_tower (k0 : Nat) (t : Core) :
    ∃ k, ∀ x≥4, ∀ e : Nat→Nat, (∀ v, e v≤tower x k0) →
      ceval e t≤tower x k := by
  -- Arbitrary constants need a threshold in base x; use their own tower level.
  induction t with
  | constant c =>
    refine ⟨c,?_⟩
    intro x hx e he
    simp only [ceval]
    have hh : ∀ j, j≤tower x j := by
      intro j
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => have h:=tower_strict x j; omega
    exact hh c
  | atom v j =>
    refine ⟨k0,?_⟩
    intro x hx e he
    simpa [ceval] using Nat.le_trans (levels_bound (e v) j) (he v)
  | add a b ia ib =>
    obtain ⟨i,hi⟩:=ia;obtain ⟨j,hj⟩:=ib
    refine ⟨max i j+1,?_⟩
    intro x hx e he
    exact (tower_pair x i j _ _ hx (by simpa [ceval] using hi x hx e he) (by simpa [ceval] using hj x hx e he)).1
  | mul a b ia ib =>
    obtain ⟨i,hi⟩:=ia;obtain ⟨j,hj⟩:=ib
    refine ⟨max i j+1,?_⟩
    intro x hx e he
    exact (tower_pair x i j _ _ hx (by simpa [ceval] using hi x hx e he) (by simpa [ceval] using hj x hx e he)).2
  | exp2 a ia =>
    obtain ⟨i,hi⟩:=ia
    refine ⟨i+1,?_⟩
    intro x hx e he
    exact Nat.pow_le_pow_right (by decide) (hi x hx e he)
  | mn a b ia ib =>
    obtain ⟨i,hi⟩:=ia
    refine ⟨i,?_⟩
    intro x hx e he
    exact Nat.le_trans (Nat.min_le_left ..) (hi x hx e he)
  | mx a b ia ib =>
    obtain ⟨i,hi⟩:=ia;obtain ⟨j,hj⟩:=ib
    refine ⟨max i j,?_⟩
    intro x hx e he
    exact Nat.max_le.mpr ⟨Nat.le_trans (hi x hx e he) (tower_mono _ (Nat.le_max_left ..)),
      Nat.le_trans (hj x hx e he) (tower_mono _ (Nat.le_max_right ..))⟩
  | subc a q ia =>
    obtain ⟨i,hi⟩:=ia
    exact ⟨i,fun x hx e he => Nat.le_trans (Nat.sub_le _ _) (hi x hx e he)⟩
  | divc a q ia =>
    obtain ⟨i,hi⟩:=ia
    exact ⟨i,fun x hx e he => Nat.le_trans (Nat.div_le_self _ _) (hi x hx e he)⟩
#print axioms tower_strict
#print axioms tower_pair
#print axioms core_tower
end ATG.G2604
namespace ATG.G2604
theorem list_tower (k0 : Nat) (ts : List Core) :
    ∃ k, ∀ x≥4, ∀ e : Nat→Nat, (∀ v, e v≤tower x k0) →
      ∀ t∈ts, ceval e t≤tower x k := by
  induction ts with
  | nil => exact ⟨0,by simp⟩
  | cons t ts ih =>
    obtain ⟨i,hi⟩:=core_tower k0 t
    obtain ⟨j,hj⟩:=ih
    refine ⟨max i j,?_⟩
    intro x hx e he a ha
    rcases List.mem_cons.mp ha with rfl|hr
    · exact Nat.le_trans (hi x hx e he) (tower_mono _ (Nat.le_max_left ..))
    · exact Nat.le_trans (hj x hx e he a hr) (tower_mono _ (Nat.le_max_right ..))
theorem term_tower (k0 : Nat) (t : Term) :
    ∃ k, ∀ x≥4, ∀ e : Nat→Nat, (∀ v, e v≤tower x k0) →
      ∀ test : Nat→Bool, teval e test t≤tower x k := by
  obtain ⟨k,hk⟩:=list_tower k0 (normalize t)
  refine ⟨k,?_⟩
  intro x hx e he test
  obtain ⟨c,hc,ht⟩:=normalize_sound e test t
  rw [←ht]
  exact hk x hx e he c hc
theorem no_all_towers_bound (x b k : Nat) (hb:b≤tower x k) :
    ¬∀ j, tower x j≤b := by
  intro h
  have ht:=tower_strict x k
  exact Nat.not_lt_of_ge (Nat.le_trans (h (k+1)) hb) ht
#print axioms term_tower
#print axioms no_all_towers_bound
end ATG.G2604
