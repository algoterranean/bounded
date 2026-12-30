import Growth2612
namespace ATG.G2612
open ATG.G2604 (ell ell_le_iff)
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
theorem grade_pair (x i j a b : Nat) (hx:4≤x)
    (ha:a≤grades x i) (hb:b≤grades x j) :
    a+b≤grades x (max i j+1) ∧ a*b≤grades x (max i j+1) := by
  let m:=grades x (max i j)
  have hmx : 4≤m := Nat.le_trans hx (grades_mono x 0 _ (Nat.zero_le _))
  have ha' : a≤m := Nat.le_trans ha (grades_mono x _ _ (Nat.le_max_left ..))
  have hb' : b≤m := Nat.le_trans hb (grades_mono x _ _ (Nat.le_max_right ..))
  have hsq := square_pow m hmx
  have h2m : 2*m≤m*m := by simpa using Nat.mul_le_mul_right m (show 2≤m by omega)
  have hg : 2^m≤G m := F_mono_level 0 _ _ (Nat.zero_le _)
  exact ⟨Nat.le_trans (show a+b≤2^m by omega) hg,Nat.le_trans (Nat.le_trans (Nat.mul_le_mul ha' hb') hsq) hg⟩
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
theorem core_grade (k0 : Nat) (t : Core) :
    ∃ k, ∀ x≥4, ∀ e : Nat→Nat, (∀ v, e v≤grades x k0) →
      ceval e t≤grades x k := by
  -- Arbitrary constants need a threshold in base x; use their own tower level.
  induction t with
  | constant c =>
    refine ⟨c,?_⟩
    intro x hx e he
    simp only [ceval]
    have hh : ∀ j, j≤grades x j := by
      intro j
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => have h:=grades_step x j; omega
    exact hh c
  | atom v j =>
    refine ⟨k0,?_⟩
    intro x hx e he
    simpa [ceval] using Nat.le_trans (levels_bound (e v) j) (he v)
  | add a b ia ib =>
    obtain ⟨i,hi⟩:=ia;obtain ⟨j,hj⟩:=ib
    refine ⟨max i j+1,?_⟩
    intro x hx e he
    exact (grade_pair x i j _ _ hx (by simpa [ceval] using hi x hx e he) (by simpa [ceval] using hj x hx e he)).1
  | mul a b ia ib =>
    obtain ⟨i,hi⟩:=ia;obtain ⟨j,hj⟩:=ib
    refine ⟨max i j+1,?_⟩
    intro x hx e he
    exact (grade_pair x i j _ _ hx (by simpa [ceval] using hi x hx e he) (by simpa [ceval] using hj x hx e he)).2
  | exp2 a ia =>
    obtain ⟨i,hi⟩:=ia
    refine ⟨i+1,?_⟩
    intro x hx e he
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (hi x hx e he)) (F_mono_level 0 _ _ (Nat.zero_le _))
  | mn a b ia ib =>
    obtain ⟨i,hi⟩:=ia
    refine ⟨i,?_⟩
    intro x hx e he
    exact Nat.le_trans (Nat.min_le_left ..) (hi x hx e he)
  | mx a b ia ib =>
    obtain ⟨i,hi⟩:=ia;obtain ⟨j,hj⟩:=ib
    refine ⟨max i j,?_⟩
    intro x hx e he
    exact Nat.max_le.mpr ⟨Nat.le_trans (hi x hx e he) (grades_mono _ _ _ (Nat.le_max_left ..)),
      Nat.le_trans (hj x hx e he) (grades_mono _ _ _ (Nat.le_max_right ..))⟩
  | subc a q ia =>
    obtain ⟨i,hi⟩:=ia
    exact ⟨i,fun x hx e he => Nat.le_trans (Nat.sub_le _ _) (hi x hx e he)⟩
  | divc a q ia =>
    obtain ⟨i,hi⟩:=ia
    exact ⟨i,fun x hx e he => Nat.le_trans (Nat.div_le_self _ _) (hi x hx e he)⟩
  | fast r k a ik ia =>
    obtain ⟨i,hi⟩:=ik; obtain ⟨j,hj⟩:=ia
    refine ⟨max i j+1,?_⟩
    intro x hx e he
    exact fast_bound r _ _ _ (Nat.le_trans (hi x hx e he) (grades_mono _ _ _ (Nat.le_max_left ..)))
      (Nat.le_trans (hj x hx e he) (grades_mono _ _ _ (Nat.le_max_right ..)))
  | tower r h a ih ia =>
    obtain ⟨i,hi⟩:=ih; obtain ⟨j,hj⟩:=ia
    refine ⟨max i j+1,?_⟩
    intro x hx e he
    have hm : 1≤grades x (max i j) := Nat.le_trans (by omega : 1≤x) (grades_mono x 0 _ (Nat.zero_le _))
    exact tower_bound r _ _ _ hm (Nat.le_trans (hi x hx e he) (grades_mono _ _ _ (Nat.le_max_left ..)))
      (Nat.le_trans (hj x hx e he) (grades_mono _ _ _ (Nat.le_max_right ..)))
theorem list_grade (k0 : Nat) (ts : List Core) :
    ∃ k, ∀ x≥4, ∀ e : Nat→Nat, (∀ v, e v≤grades x k0) →
      ∀ t∈ts, ceval e t≤grades x k := by
  induction ts with
  | nil => exact ⟨0,by simp⟩
  | cons t ts ih =>
    obtain ⟨i,hi⟩:=core_grade k0 t
    obtain ⟨j,hj⟩:=ih
    refine ⟨max i j,?_⟩
    intro x hx e he a ha
    rcases List.mem_cons.mp ha with rfl|hr
    · exact Nat.le_trans (hi x hx e he) (grades_mono _ _ _ (Nat.le_max_left ..))
    · exact Nat.le_trans (hj x hx e he a hr) (grades_mono _ _ _ (Nat.le_max_right ..))
theorem term_grade (k0 : Nat) (t : Term) :
    ∃ k, ∀ x≥4, ∀ e : Nat→Nat, (∀ v, e v≤grades x k0) →
      ∀ test : Nat→Bool, teval e test t≤grades x k := by
  obtain ⟨k,hk⟩:=list_grade k0 (normalize t)
  refine ⟨k,?_⟩
  intro x hx e he test
  obtain ⟨c,hc,ht⟩:=normalize_sound e test t
  rw [←ht]
  exact hk x hx e he c hc
#print axioms core_grade
#print axioms term_grade
end ATG.G2612
