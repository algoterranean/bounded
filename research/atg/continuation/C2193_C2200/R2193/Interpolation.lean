import Std
namespace R2193Interpolation
def fact : Nat → Int
| 0 => 1
| n+1 => (Int.ofNat (n+1)) * fact n
def fall : Nat → Int → Int
| 0, _ => 1
| n+1, x => (x-Int.ofNat n)*fall n x

theorem fall_zero (m:Nat) : fall (m+1) 0 = 0 := by
  induction m with
  | zero => decide
  | succ m ih => change (0-Int.ofNat (m+1))*fall (m+1) 0 = 0; rw [ih]; simp

theorem delta_fall (m:Nat) (x:Int) :
    fall (m+1) (x+1) - fall (m+1) x = Int.ofNat (m+1)*fall m x := by
  induction m with
  | zero => simp [fall]; omega
  | succ m ih =>
    simp only [fall] at ⊢
    -- Keep the lower-degree factors as atomic terms.
    have hi := ih
    simp only [fall] at hi
    grind

theorem factorial_dvd_fall (m:Nat) (x:Int) : fact m ∣ fall m x := by
  induction m generalizing x with
  | zero => exact Int.one_dvd _
  | succ m ih =>
    have step (y:Int) : fact (m+1) ∣ fall (m+1) (y+1) - fall (m+1) y := by
      rw [delta_fall]
      exact Int.mul_dvd_mul (Int.dvd_refl _) (ih y)
    have hb : fact (m+1) ∣ fall (m+1) 0 := by rw [fall_zero]; exact Int.dvd_zero _
    have hf (n:Nat) : fact (m+1) ∣ fall (m+1) (Int.ofNat n) := by
      induction n with
      | zero => exact hb
      | succ n hn =>
        change fact (m+1) ∣ fall (m+1) (↑(n+1):Int)
        rw [Int.natCast_succ]
        have h := Int.dvd_add (step (Int.ofNat n)) hn
        simpa using h
    have hg (n:Nat) : fact (m+1) ∣ fall (m+1) (-Int.ofNat n) := by
      induction n with
      | zero => exact hb
      | succ n hn =>
        let y : Int := -Int.ofNat (n+1)
        have he : y+1 = -Int.ofNat n := by simp [y,Int.natCast_succ]; omega
        have hd := step y
        rw [he] at hd
        have h := Int.dvd_sub hn hd
        have heq : fall (m+1) (-Int.ofNat n) - (fall (m+1) (-Int.ofNat n)-fall (m+1) y) = fall (m+1) y := by omega
        rw [heq] at h
        exact h
    cases x with
    | ofNat n => exact hf n
    | negSucc n => rw [Int.negSucc_eq]; exact hg (n+1)

def weighted (m:Nat) (xs:List (Int×Int)):Int :=
  (xs.map fun (a,c)=>c*fall m a).sum

theorem weighted_divisible (m:Nat) (xs:List (Int×Int)) : fact m ∣ weighted m xs := by
  induction xs with
  | nil => exact Int.dvd_zero _
  | cons x xs ih =>
    change fact m ∣ x.2*fall m x.1+weighted m xs
    exact Int.dvd_add (Int.dvd_trans (factorial_dvd_fall m x.1) (Int.dvd_mul_left _ _)) ih

-- Every universal linear exact leading-coefficient extractor must in particular
-- extract the coefficient 1 of fall_m. Thus its cleared denominator is divisible by m!.
theorem every_integer_node_denominator (m:Nat) (D:Int) (xs:List (Int×Int))
    (exactOnMonicFall : weighted m xs = D) : fact m ∣ D := by
  rw [←exactOnMonicFall]; exact weighted_divisible m xs

def delta : Nat → (Int→Int) → Int → Int
| 0,f,x => f x
| n+1,f,x => delta n (fun y => f (y+1)-f y) x

theorem delta_scale (n:Nat)(c:Int)(f:Int→Int)(x:Int) :
    delta n (fun y => c*f y) x = c*delta n f x := by
  induction n generalizing f x with
  | zero => rfl
  | succ n ih =>
    simp only [delta]
    simp only [←Int.mul_sub]
    exact ih _ _

theorem delta_top_fall (n:Nat)(x:Int):delta n (fall n) x=fact n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [delta]
    have he : (fun y => fall (n+1) (y+1)-fall (n+1) y) = (fun y=>Int.ofNat (n+1)*fall n y) := by
      funext y; exact delta_fall n y
    rw [he,delta_scale,ih]; rfl

theorem delta_constant (n:Nat)(c x:Int):delta (n+1) (fun _ => c) x=0 := by
  induction n generalizing c x with
  | zero => simp [delta]
  | succ n ih =>
    simp only [delta,Int.sub_self]
    change delta (n+1) (fun _ => (0:Int)) x = 0
    exact ih _ _

theorem denominator_after_weight_factor (m:Nat)(g:Int)(xs:List (Int×Int))
    (h:∀ x∈xs, g ∣ x.2): g*fact m ∣ weighted m xs := by
  induction xs with
  | nil => exact Int.dvd_zero _
  | cons x xs ih =>
    change g*fact m ∣ x.2*fall m x.1+weighted m xs
    exact Int.dvd_add (Int.mul_dvd_mul (h x (by simp)) (factorial_dvd_fall m x.1))
      (ih (by intro y hy; exact h y (by simp [hy])))

theorem exact_denominator_with_common_weight_factor (m:Nat)(g D:Int)(xs:List (Int×Int))
    (h:∀ x∈xs, g ∣ x.2) (he:weighted m xs=D) : g*fact m ∣ D := by
  rw [←he]; exact denominator_after_weight_factor m g xs h

theorem delta_add (n:Nat)(f g:Int→Int)(x:Int) :
    delta n (fun y=>f y+g y) x = delta n f x+delta n g x := by
  induction n generalizing f g x with
  | zero => rfl
  | succ n ih =>
    simp only [delta]
    have he : (fun y=>f (y+1)+g (y+1)-(f y+g y)) =
        (fun y=>(f (y+1)-f y)+(g (y+1)-g y)) := by funext y; omega
    rw [he,ih]

theorem delta_below (m k:Nat)(x:Int)(h:m<k) : delta k (fall m) x=0 := by
  induction m generalizing k x with
  | zero => cases k with
    | zero => omega
    | succ k => exact delta_constant _ _ _
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [delta]
      have he : (fun y => fall (m+1) (y+1)-fall (m+1) y) = (fun y=>Int.ofNat (m+1)*fall m y) := by
        funext y; exact delta_fall m y
      rw [he,delta_scale,ih k x (by omega)]; simp

def fallPoly (c:List (Nat×Int)) (x:Int):Int := (c.map fun (i,a)=>a*fall i x).sum
theorem delta_poly_below (n:Nat)(c:List (Nat×Int))(x:Int)(h:∀ a∈c,a.1<n) :
    delta n (fallPoly c) x=0 := by
  induction c with
  | nil => cases n with
    | zero => rfl
    | succ n => exact delta_constant _ _ _
  | cons a c ih =>
    have he : fallPoly (a::c) = (fun y=>a.2*fall a.1 y+fallPoly c y) := rfl
    rw [he,delta_add,delta_scale,delta_below a.1 n x (h a (by simp)),
      ih (by intro b hb; exact h b (by simp [hb]))]
    simp

theorem exact_leading_fall_basis (n:Nat)(a:Int)(c:List (Nat×Int))(x:Int)
    (h:∀ b∈c,b.1<n): delta n (fun y=>a*fall n y+fallPoly c y) x = a*fact n := by
  rw [delta_add,delta_scale,delta_top_fall,delta_poly_below n c x h]; simp

#print axioms fall_zero
#print axioms delta_fall
#print axioms factorial_dvd_fall
#print axioms weighted_divisible
#print axioms every_integer_node_denominator
#print axioms delta_scale
#print axioms delta_top_fall
#print axioms delta_constant
#print axioms denominator_after_weight_factor
#print axioms exact_denominator_with_common_weight_factor
#print axioms delta_add
#print axioms delta_below
#print axioms delta_poly_below
#print axioms exact_leading_fall_basis
end R2193Interpolation
