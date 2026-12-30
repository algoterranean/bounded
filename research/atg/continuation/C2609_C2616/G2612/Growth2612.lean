import Normalize2612
namespace ATG.G2612
def F (k x : Nat) := (trace k x).1
theorem F_ge (k x : Nat) : x≤F k x := by
  unfold F;rw [trace_orbit];exact orb_ge _ _
theorem repeat_ge (f : Nat→Trace) (hf:∀ x,x≤(f x).1) (n x : Nat) :
    x≤(repeatTrace f n x).1 := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (hf x) (ih (f x).1)
theorem repeat_mono_x (f : Nat→Trace) (hf:∀ a b,a≤b→(f a).1≤(f b).1)
    (n a b : Nat) (h:a≤b) : (repeatTrace f n a).1≤(repeatTrace f n b).1 := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih _ _ (hf a b h)
theorem repeat_step (f : Nat→Trace) (hg:∀ x,x≤(f x).1)
    (hm:∀ a b,a≤b→(f a).1≤(f b).1) (n x : Nat) :
    (repeatTrace f n x).1≤(repeatTrace f (n+1) x).1 := by
  exact repeat_mono_x f hm n x (f x).1 (hg x)
theorem repeat_mono_n (f : Nat→Trace) (hg:∀ x,x≤(f x).1)
    (hm:∀ a b,a≤b→(f a).1≤(f b).1) (n m x : Nat) (h:n≤m) :
    (repeatTrace f n x).1≤(repeatTrace f m x).1 := by
  induction m with
  | zero =>
    have hh:n=0:=by omega
    rw [hh]
    exact Nat.le_refl _
  | succ m ih =>
    by_cases hh:n=m+1
    · rw [hh]
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (repeat_step f hg hm m x)
theorem F_mono_x (k a b : Nat) (h:a≤b) : F k a≤F k b := by
  induction k generalizing a b with
  | zero => exact Nat.pow_le_pow_right (by decide) h
  | succ k ih =>
    change (repeatTrace (trace k) (a+2) a).1≤(repeatTrace (trace k) (b+2) b).1
    exact Nat.le_trans (repeat_mono_x _ ih _ a b h)
      (repeat_mono_n _ (F_ge k) ih _ _ b (by omega))
theorem F_level_step (k x : Nat) : F k x≤F (k+1) x := by
  change (trace k x).1 ≤ (repeatTrace (trace k) (x+2) x).1
  exact repeat_ge _ (F_ge k) (x+1) _
theorem F_mono_level (k j x : Nat) (h:k≤j) : F k x≤F j x := by
  induction j with
  | zero =>
    have hh:k=0:=by omega
    rw [hh]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hh:k=j+1
    · rw [hh]
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (F_level_step j x)
theorem orb_mono_x (a b n : Nat) (h:a≤b) : orb a n≤orb b n := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih _ _ (Nat.pow_le_pow_right (by decide) h)
theorem repeat_zero_count (n x : Nat) : (repeatTrace (trace 0) n x).2=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change 1+(repeatTrace (trace 0) n (E x)).2=n+1
    rw [ih (E x)];omega
theorem F_one (x : Nat) : F 1 x=orb x (x+2) := by
  unfold F;rw [trace_orbit]
  change orb x (repeatTrace (trace 0) (x+2) x).2=orb x (x+2)
  rw [repeat_zero_count]
def G (x : Nat) := F x x
theorem G_gt (x : Nat) : x<G x := Nat.lt_of_lt_of_le (E_gt x) (F_mono_level 0 x x (Nat.zero_le _))
theorem G_mono {a b : Nat} (h:a≤b) : G a≤G b :=
  Nat.le_trans (F_mono_x a a b h) (F_mono_level a b b h)
theorem fast_bound (r k x M : Nat) (hk:k≤M) (hx:x≤M) :
    Q r k x≤G M := by
  unfold Q G
  have h := orb_mono_count x ((trace k x).2-r) (trace k x).2 (Nat.sub_le _ _)
  rw [←trace_orbit] at h
  exact Nat.le_trans h (Nat.le_trans (F_mono_x k x M hx) (F_mono_level k M M hk))
theorem tower_bound (r h x M : Nat) (hm:1≤M) (hh:h≤M) (hx:x≤M) :
    towerPeel r h x≤G M := by
  unfold towerPeel G
  have h1:=orb_mono_x x M (h-r) hx
  have h2:=orb_mono_count M (h-r) (M+2) (by omega)
  rw [←F_one] at h2
  exact Nat.le_trans h1 (Nat.le_trans h2 (F_mono_level 1 M M hm))
def grades (x : Nat) : Nat→Nat
  | 0 => x
  | k+1 => G (grades x k)
theorem grades_step (x k : Nat) : grades x k<grades x (k+1) := G_gt _
theorem grades_mono (x i j : Nat) (h:i≤j) : grades x i≤grades x j := by
  induction j with
  | zero =>
    have he:i=0:=by omega
    rw [he]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases he:i=j+1
    · rw [he]
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (grades_step x j))
theorem no_all_grades_bound (x B k : Nat) (hb:B≤grades x k) :
    ¬∀ j, grades x j≤B := by
  intro h
  exact Nat.not_lt_of_ge (Nat.le_trans (h (k+1)) hb) (grades_step x k)
#print axioms F_mono_x
#print axioms F_mono_level
#print axioms fast_bound
#print axioms tower_bound
#print axioms no_all_grades_bound
end ATG.G2612
