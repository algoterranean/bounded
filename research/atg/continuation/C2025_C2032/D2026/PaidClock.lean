import Std
namespace D2026

def cap (s x : Nat) := min s x
def mulstep (b s x : Nat) := cap s (b*x)
def pay (b s : Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => mulstep b s (pay b s k x)

theorem cap_mono {s x y : Nat} (h : x ≤ y) : cap s x ≤ cap s y := by
  unfold cap; omega

theorem cap_mul (b s x : Nat) (hb : 1 ≤ b) : mulstep b s (cap s x) = cap s (b*x) := by
  by_cases h : x ≤ s
  · simp [mulstep,cap,Nat.min_eq_right h]
  · have hs : s ≤ x := by omega
    have h1 : s ≤ b*s := by simpa using Nat.mul_le_mul_right s hb
    have h2 : s ≤ b*x := Nat.le_trans hs (by simpa using Nat.mul_le_mul_right x hb)
    simp [mulstep,cap,Nat.min_eq_left hs,Nat.min_eq_left h1,Nat.min_eq_left h2]

theorem pay_add (b s k l x : Nat) : pay b s (k+l) x = pay b s l (pay b s k x) := by
  induction l with
  | zero => simp [pay]
  | succ l ih => change mulstep b s (pay b s (k+l) x) = mulstep b s (pay b s l (pay b s k x)); rw [ih]

theorem pay_fixed (b s k x : Nat) (hb : 1 ≤ b) (hx : x ≤ s) : pay b s k x = cap s (b^k*x) := by
  induction k with
  | zero => simp [pay,cap,Nat.min_eq_right hx]
  | succ k ih => rw [pay,ih,cap_mul _ _ _ hb,Nat.pow_succ']; simp [Nat.mul_assoc]

theorem pay_le (b s k x : Nat) (hx : x ≤ s) : pay b s k x ≤ s := by
  cases k with
  | zero => exact hx
  | succ k => exact Nat.min_le_left _ _

theorem block_square (b B s t v w : Nat) (hb : 1 ≤ b) (hB : B^2 ≤ b^28)
    (hs : w ≤ s) (h : cap s (v*v) ≤ w) :
    cap s ((mulstep B t v)*(mulstep B t v)) ≤ pay b s 28 w := by
  rw [pay_fixed _ _ _ _ hb hs]
  have h1 : mulstep B t v ≤ B*v := Nat.min_le_right _ _
  have h2 : mulstep B t v * mulstep B t v ≤ (B*v)*(B*v) := Nat.mul_le_mul h1 h1
  apply Nat.le_trans (cap_mono h2)
  have hr : (B*v)*(B*v) = B^2*(v*v) := by simp [Nat.pow_two,Nat.mul_left_comm,Nat.mul_comm]
  rw [hr]
  by_cases hv : v*v ≤ s
  · have hh : v*v ≤ w := by simpa [cap,Nat.min_eq_right hv] using h
    exact cap_mono (Nat.mul_le_mul hB hh)
  · have hv' : s ≤ v*v := by omega
    have hw : s ≤ w := by simpa [cap,Nat.min_eq_left hv'] using h
    have hp : 1 ≤ b^28 := Nat.one_le_pow _ _ hb
    have hp' : s ≤ b^28*w := Nat.le_trans hw (by simpa using Nat.mul_le_mul_right w hp)
    simpa [cap,Nat.min_eq_left hp'] using (Nat.min_le_left s (B^2*(v*v)))

theorem paid_square (b B s t : Nat) (d : Nat) (hb : 1 ≤ b) (hs : 1 ≤ s)
    (hB : B^2 ≤ b^28) :
    cap s (pay B t d 1 * pay B t d 1) ≤ pay b s (28*d) 1 := by
  induction d with
  | zero => simp [pay,cap,Nat.min_eq_right hs]
  | succ d ih =>
    rw [Nat.mul_succ,pay_add,pay]
    exact block_square _ _ _ _ _ _ hb hB (pay_le _ _ _ _ hs) ih

theorem pay_nondecreasing (b s k x : Nat) (hb : 1 ≤ b) (hx : x ≤ s) :
    pay b s k x ≤ pay b s (k+1) x := by
  change pay b s k x ≤ min s (b*pay b s k x)
  have h := pay_le b s k x hx
  have hm : pay b s k x ≤ b*pay b s k x := by simpa using Nat.mul_le_mul_right (pay b s k x) hb
  omega

theorem pay_extensive (b s k x : Nat) (hb : 1 ≤ b) (hx : x ≤ s) : x ≤ pay b s k x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (pay_nondecreasing _ _ _ _ hb hx)

theorem paid_saturation (b B s t m d : Nat) (hb : 2 ≤ b) (hs : 1 ≤ s)
    (hB : B^2 ≤ b^28) (hm : m^2 ≤ b^28) (ht : pay B t d 1 = t)
    (hcost : s ≤ b^12 * (max m t)^2) : pay b s (28*d+28+12) 1 = s := by
  let y := pay b s (28*d) 1
  let z := pay b s 28 y
  have hy : y ≤ s := pay_le _ _ _ _ hs
  have hzy : y ≤ z := pay_extensive _ _ _ _ (by omega) hy
  have hz : z ≤ s := pay_le _ _ _ _ hy
  have hty : cap s (t*t) ≤ y := by simpa [y,ht] using paid_square b B s t d (by omega) hs hB
  have hy1 : 1 ≤ y := pay_extensive _ _ _ _ (by omega) hs
  have hzval : z = cap s (b^28*y) := pay_fixed _ _ _ _ (by omega) hy
  have hmz : cap s (m*m) ≤ z := by
    rw [hzval,←Nat.pow_two]
    have h : m^2 ≤ b^28*y := by exact Nat.le_trans hm (by simpa using Nat.mul_le_mul_left (b^28) hy1)
    exact cap_mono h
  have htz : cap s (t*t) ≤ z := Nat.le_trans hty hzy
  have hmax : cap s ((max m t)^2) ≤ z := by
    by_cases h : m ≤ t
    · simpa [Nat.max_eq_right h,Nat.pow_two] using htz
    · have h' : t ≤ m := by omega
      simpa [Nat.max_eq_left h',Nat.pow_two] using hmz
  rw [pay_add,pay_add]
  change pay b s 12 z = s
  rw [pay_fixed _ _ _ _ (by omega) hz]
  by_cases h : (max m t)^2 ≤ s
  · have h' : (max m t)^2 ≤ z := by simpa [cap,Nat.min_eq_right h] using hmax
    have h'' := Nat.le_trans hcost (Nat.mul_le_mul_left (b^12) h')
    simp [cap,Nat.min_eq_left h'']
  · have h' : s ≤ (max m t)^2 := by omega
    have h'' : s ≤ z := by simpa [cap,Nat.min_eq_left h'] using hmax
    have hp : 1 ≤ b^12 := Nat.one_le_pow _ _ (by omega)
    have he : s ≤ b^12*z := Nat.le_trans h'' (by simpa using Nat.mul_le_mul_right z hp)
    simp [cap,Nat.min_eq_left he]

theorem physical_bound (n k p t T : Nat) (ht : 1 ≤ t) (hk : k ≤ p)
    (h : T ≤ 128*(n+k+2+(p+2)^2+(t+2)^2)) :
    T ≤ (n+2)^12 * (max (max (n+2) (p+2)) t)^2 := by
  let m := max (max (n+2) (p+2)) t
  have hm : 1 ≤ m := Nat.le_trans ht (Nat.le_max_right _ _)
  have hn : n+2 ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hp : p+2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have htt : t ≤ m := Nat.le_max_right _ _
  have h1 : n+k+2 ≤ 2*m := by omega
  have h2 : (p+2)^2 ≤ m^2 := Nat.pow_le_pow_left hp 2
  have h3 : (t+2)^2 ≤ (3*m)^2 := Nat.pow_le_pow_left (by omega) 2
  have he : (3*m)^2 = 9*m^2 := by simp [Nat.pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [he] at h3
  have hm2 : m ≤ m^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right m hm
  have H : T ≤ 1536*m^2 := by omega
  have hb : 1536 ≤ (n+2)^12 := Nat.le_trans (by decide : 1536 ≤ (2:Nat)^12) (Nat.pow_le_pow_left (by omega) 12)
  exact Nat.le_trans H (Nat.mul_le_mul_right _ hb)

theorem replay_fuel_slack (n k p t : Nat) (hkp : k ≤ p) :
    128*(n+k+2+(p+2)^2+(t+2)^2) ≤ 128*(n+2+(p+3)^2+(t+3)^2) := by
  have hp : (p+3)^2 = (p+2)^2 + 2*p + 5 := by
    simp [Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega
  have ht : (t+2)^2 ≤ (t+3)^2 := Nat.pow_le_pow_left (by omega) 2
  apply Nat.mul_le_mul_left
  omega

theorem source_base_bound (b p k : Nat) (hb : 2 ≤ b) (hp : p ≤ 602*b^2) (hk : k ≤ p) :
    (k+2)^2 ≤ b^28 ∧ (max b (p+2))^2 ≤ b^28 := by
  have h602 : 602 ≤ b^10 := Nat.le_trans (by decide : 602 ≤ (2:Nat)^10) (Nat.pow_le_pow_left hb 10)
  have hs : p ≤ b^12 := by
    calc p ≤ 602*b^2 := hp
         _ ≤ b^10*b^2 := Nat.mul_le_mul_right _ h602
         _ = b^12 := by rw [←Nat.pow_add]
  have h2 : 2 ≤ b^12 := Nat.le_trans (by decide : 2 ≤ (2:Nat)^12) (Nat.pow_le_pow_left hb 12)
  have h4 : 4 ≤ b^2 := Nat.le_trans (by decide : 4 ≤ (2:Nat)^2) (Nat.pow_le_pow_left hb 2)
  have he : b^12*4 ≤ b^14 := by
    calc b^12*4 ≤ b^12*b^2 := Nat.mul_le_mul_left _ h4
         _ = b^14 := by rw [←Nat.pow_add]
  have h : p+2 ≤ b^14 := by omega
  have hb' : b ≤ b^14 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 14))
  have hm : max b (p+2) ≤ b^14 := by omega
  have hK : k+2 ≤ b^14 := by omega
  constructor
  · calc (k+2)^2 ≤ (b^14)^2 := Nat.pow_le_pow_left hK 2
         _ = b^28 := by rw [←Nat.pow_mul]
  · calc (max b (p+2))^2 ≤ (b^14)^2 := Nat.pow_le_pow_left hm 2
         _ = b^28 := by rw [←Nat.pow_mul]

#print axioms replay_fuel_slack
#print axioms source_base_bound
#print axioms physical_bound
#print axioms paid_saturation
#print axioms cap_mul
#print axioms pay_add
#print axioms pay_fixed
#print axioms block_square
#print axioms paid_square
end D2026
