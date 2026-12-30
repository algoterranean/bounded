import Std

/-! Core exact modular rank lift and projection. This standalone theorem uses
nat-indexed finite prefixes, not yet the project's literal bitstring codec. -/
namespace ATG.GeoSISLift1095

def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumN n f + f n

theorem sum_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, sumN, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_add (n : Nat) (f g : Nat → Nat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, sumN, sumN, ih]
    ac_rfl

theorem sum_mul (n q : Nat) (f : Nat → Nat) :
    sumN n (fun i => q * f i) = q * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN, sumN, ih, Nat.mul_add]

theorem sum_mod_congr {n q : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i % q = g i % q) :
    sumN n f % q = sumN n g % q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, sumN, Nat.add_mod (sumN n f), Nat.add_mod (sumN n g),
      ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumN, ih]

theorem sum_single {n j : Nat} (hj : j < n) (a : Nat) :
    sumN n (fun i => if i = j then a else 0) = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hh : j = n
    · subst j
      rw [sumN, if_pos rfl]
      have hz : sumN n (fun i => if i = n then a else 0) = 0 := by
        calc
          _ = sumN n (fun _ => 0) := sum_congr (fun i hi => if_neg (by omega))
          _ = 0 := sum_zero n
      simp [hz]
    · rw [sumN, if_neg (Ne.symm hh), ih (by omega), Nat.add_zero]

def bit : Bool → Nat | false => 0 | true => 1

def diff (q : Nat) (x y : Bool) : Nat :=
  if x = y then 0 else if x then 1 else q-1

def negBit (x y : Bool) : Nat := if x = false ∧ y = true then 1 else 0

theorem diff_balance {q : Nat} (hq : 3 ≤ q) (x y : Bool) :
    diff q x y + bit y = bit x + q * negBit x y := by
  cases x <;> cases y <;> simp [diff, bit, negBit] <;> omega

theorem diff_lt {q : Nat} (hq : 3 ≤ q) (x y : Bool) : diff q x y < q := by
  cases x <;> cases y <;> simp [diff] <;> omega

theorem diff_lit (q : Nat) (x y : Bool) :
    diff q x y = 0 ∨ diff q x y = 1 ∨ diff q x y = q-1 := by
  cases x <;> cases y <;> simp [diff]

theorem minus_one_square_mod {q : Nat} (hq : 3 ≤ q) :
    (q-1)*(q-1) % q = 1 := by
  have h1 : (q-1)+1=q := by omega
  have h2 : q-2+1=q-1 := by omega
  have h3 : (q-1)*(q-1)+(q-1) = q*(q-1) := by
    calc
      _ = (q-1)*((q-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [h1, Nat.mul_comm]
  have h4 : q*(q-1) = q*(q-2)+q := by rw [←h2, Nat.mul_add, Nat.mul_one]
  have hs : (q-1)*(q-1) = 1+q*(q-2) := by omega
  rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem diff_square {q : Nat} (hq : 3 ≤ q) {x y : Bool} (h : x ≠ y) :
    diff q x y * diff q x y % q = 1 := by
  cases x <;> cases y <;> simp_all [diff, minus_one_square_mod hq, Nat.mod_eq_of_lt (show 1<q by omega)]

theorem diff_cube {q : Nat} (hq : 3 ≤ q) (x y : Bool) :
    (diff q x y * diff q x y % q) * diff q x y % q = diff q x y := by
  by_cases h : x = y
  · simp [diff, h]
  · rw [diff_square hq h, Nat.one_mul, Nat.mod_eq_of_lt (diff_lt hq x y)]

def weighted (m : Nat) (a z : Nat→Nat) : Nat := sumN m (fun i => a i * z i)

theorem weighted_balance {q : Nat} (hq : 3 ≤ q) (m : Nat)
    (a : Nat→Nat) (x y : Nat→Bool) :
    weighted m a (fun i => diff q (x i) (y i)) +
      weighted m a (fun i => bit (y i)) =
    weighted m a (fun i => bit (x i)) +
      q * weighted m a (fun i => negBit (x i) (y i)) := by
  simp only [weighted]
  rw [←sum_add, ←sum_mul, ←sum_add]
  apply sum_congr
  intro i _
  calc
    _ = a i * (diff q (x i) (y i) + bit (y i)) := by rw [Nat.mul_add]
    _ = a i * (bit (x i) + q * negBit (x i) (y i)) := by rw [diff_balance hq]
    _ = _ := by rw [Nat.mul_add]; congr 1; ac_rfl

theorem mod_cancel_zero {q a b : Nat} (hq : 0<q)
    (h : (a+b)%q = b%q) : a%q=0 := by
  rw [Nat.add_mod] at h
  have ha := Nat.mod_lt a hq
  have hb := Nat.mod_lt b hq
  by_cases hh : a%q+b%q<q
  · rw [Nat.mod_eq_of_lt hh] at h
    omega
  · have hh2 : a%q+b%q-q<q := by omega
    rw [Nat.mod_eq_sub_mod (by omega : a%q+b%q≥q), Nat.mod_eq_of_lt hh2] at h
    omega

theorem weighted_collision_iff {q : Nat} (hq : 3≤q) (m : Nat)
    (a : Nat→Nat) (x y : Nat→Bool) :
    weighted m a (fun i => bit (x i)) % q =
      weighted m a (fun i => bit (y i)) % q ↔
    weighted m a (fun i => diff q (x i) (y i)) % q = 0 := by
  have h := congrArg (fun k : Nat => k%q) (weighted_balance hq m a x y)
  simp only [Nat.add_mul_mod_self_left] at h
  constructor
  · intro hc
    rw [hc] at h
    exact mod_cancel_zero (by omega) h
  · intro hz
    rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h
    exact h.symm

def dim (m : Nat) := 3*m+1
def zi (i : Nat) := 1+i
def ti (m i : Nat) := 1+m+i
def ui (m i : Nat) := 1+2*m+i

def pointVec (m : Nat) (z t u : Nat→Nat) (k : Nat) : Nat :=
  if k=0 then 1 else if k≤m then z (k-1)
  else if k≤2*m then t (k-(m+1)) else u (k-(2*m+1))

theorem v_chart (m : Nat) (z t u : Nat→Nat) : pointVec m z t u 0=1 := by simp [pointVec]
theorem v_z {m i : Nat} (hi : i<m) (z t u : Nat→Nat) :
    pointVec m z t u (zi i)=z i := by
  simp [pointVec, zi, show 1+i≤m by omega,
    show 1+i-1=i by omega]
theorem v_t {m i : Nat} (hi : i<m) (z t u : Nat→Nat) :
    pointVec m z t u (ti m i)=t i := by
  simp [pointVec, ti, show ¬(1+m+i≤m) by omega,
    show 1+m+i≤2*m by omega, show 1+m+i-(m+1)=i by omega]
theorem v_u {m i : Nat} (_hi : i<m) (z t u : Nat→Nat) :
    pointVec m z t u (ui m i)=u i := by
  simp [pointVec, ui, show ¬(1+2*m+i≤m) by omega,
    show ¬(1+2*m+i≤2*m) by omega, show 1+2*m+i-(2*m+1)=i by omega]

def mkW (q : Nat) (v : Nat→Nat) (i j : Nat) : Nat := v i * v j % q

structure LitPoint (q n m : Nat) (A W : Nat→Nat→Nat) : Prop where
  chart : W 0 0 = 1
  residue : ∀ i j, i<dim m → j<dim m → W i j<q
  symm : ∀ i j, i<dim m → j<dim m → W i j=W j i
  rank : ∀ i j, i<dim m → j<dim m → W i j=(W i 0*W 0 j)%q
  square : ∀ i, i<m → W 0 (ti m i)=W (zi i) (zi i)
  cube : ∀ i, i<m → W (ti m i) (zi i)=W 0 (zi i)
  rows : ∀ r, r<n → weighted m (A r) (fun i => W 0 (zi i)) % q = 0
  nonzero : sumN m (fun i => W (zi i) (ui m i)) % q = 1
  literal : ∀ i, i<m → W 0 (zi i)=0 ∨ W 0 (zi i)=1 ∨ W 0 (zi i)=q-1

def xProj (_q : Nat) (W : Nat→Nat→Nat) (i : Nat) : Bool := decide (W 0 (zi i)=1)
def yProj (q : Nat) (W : Nat→Nat→Nat) (i : Nat) : Bool := decide (W 0 (zi i)=q-1)

theorem proj_diff {q n m : Nat} (hq : 3≤q) {A W : Nat→Nat→Nat}
    (hW : LitPoint q n m A W) {i : Nat} (hi : i<m) :
    diff q (xProj q W i) (yProj q W i) = W 0 (zi i) := by
  rcases hW.literal i hi with h|h|h
  · simp [xProj,yProj,diff,h,show 0≠q-1 by omega]
  · simp [xProj,yProj,diff,h,show 1≠q-1 by omega]
  · simp [xProj,yProj,diff,h,show q-1≠1 by omega]

theorem project {q n m : Nat} (hq : 3≤q) {A W : Nat→Nat→Nat}
    (hW : LitPoint q n m A W) :
    (∃ i, i<m ∧ xProj q W i ≠ yProj q W i) ∧
    (∀ r, r<n → weighted m (A r) (fun i => bit (xProj q W i)) % q =
      weighted m (A r) (fun i => bit (yProj q W i)) % q) := by
  constructor
  · classical
    by_cases hn : ∃ i, i<m ∧ xProj q W i ≠ yProj q W i
    · exact hn
    · have hz (i : Nat) (hi : i<m) : W 0 (zi i)=0 := by
        have he : xProj q W i = yProj q W i := by
          by_cases h : xProj q W i = yProj q W i
          · exact h
          · exact False.elim (hn ⟨i,hi,h⟩)
        rw [←proj_diff hq hW hi, diff, if_pos he]
      have hs : sumN m (fun i => W (zi i) (ui m i))=0 := by
        calc
          _ = sumN m (fun _ => 0) := by
            apply sum_congr
            intro i hi
            have hzi : zi i<dim m := by simp [zi,dim]; omega
            have hui : ui m i<dim m := by simp [ui,dim]; omega
            rw [hW.rank _ _ hzi hui,hW.symm (zi i) 0 hzi (by simp [dim]),hz i hi]
            simp
          _ = 0 := sum_zero m
      have hc := hW.nonzero
      rw [hs, Nat.zero_mod] at hc
      omega
  · intro r hr
    apply (weighted_collision_iff hq m (A r) (xProj q W) (yProj q W)).2
    unfold weighted
    rw [sum_congr (fun i hi => congrArg (fun z => A r i*z) (proj_diff hq hW hi))]
    exact hW.rows r hr

def liftW (q m j : Nat) (x y : Nat→Bool) : Nat→Nat→Nat :=
  mkW q (pointVec m (fun i => diff q (x i) (y i))
    (fun i => diff q (x i) (y i) * diff q (x i) (y i) % q)
    (fun i => if i=j then diff q (x i) (y i) else 0))

theorem lift {q n m j : Nat} (hq : 3≤q) (hj : j<m) (A : Nat→Nat→Nat)
    (x y : Nat→Bool) (hneq : x j ≠ y j)
    (hcoll : ∀ r, r<n → weighted m (A r) (fun i => bit (x i)) % q =
      weighted m (A r) (fun i => bit (y i)) % q) :
    LitPoint q n m A (liftW q m j x y) := by
  let z := fun i => diff q (x i) (y i)
  let t := fun i => z i*z i%q
  let u := fun i => if i=j then z i else 0
  let v := pointVec m z t u
  change LitPoint q n m A (mkW q v)
  have h0 : v 0=1 := v_chart m z t u
  have hzi (i : Nat) (hi : i<m) : v (zi i)=z i := v_z hi z t u
  have hti (i : Nat) (hi : i<m) : v (ti m i)=t i := v_t hi z t u
  have hui (i : Nat) (hi : i<m) : v (ui m i)=u i := v_u hi z t u
  have hzlt (i : Nat) : z i<q := diff_lt hq _ _
  have htlt (i : Nat) : t i<q := Nat.mod_lt _ (by omega)
  have hread (i : Nat) (hi : i<m) : mkW q v 0 (zi i)=z i := by
    rw [mkW,h0,hzi i hi,Nat.one_mul,Nat.mod_eq_of_lt (hzlt i)]
  constructor
  · simp [mkW,h0,Nat.mod_eq_of_lt (show 1<q by omega)]
  · intro i j _ _
    exact Nat.mod_lt _ (by omega)
  · intro i j _ _
    simp [mkW,Nat.mul_comm]
  · intro i j _ _
    simp only [mkW,h0,Nat.mul_one,Nat.one_mul]
    exact Nat.mul_mod _ _ _
  · intro i hi
    simp only [mkW,h0,hti i hi,hzi i hi,Nat.one_mul,Nat.mod_eq_of_lt (htlt i)]
    rfl
  · intro i hi
    rw [hread i hi,mkW,hti i hi,hzi i hi]
    exact diff_cube hq _ _
  · intro r hr
    unfold weighted
    rw [sum_congr (fun i hi => congrArg (fun a => A r i*a) (hread i hi))]
    exact (weighted_collision_iff hq m (A r) x y).1 (hcoll r hr)
  · have hs : sumN m (fun i => mkW q v (zi i) (ui m i))=1 := by
      calc
        _ = sumN m (fun i => if i=j then 1 else 0) := by
          apply sum_congr
          intro i hi
          rw [mkW,hzi i hi,hui i hi]
          by_cases he : i=j
          · subst i
            simp only [u, if_pos rfl]
            exact diff_square hq hneq
          · simp [u,he]
        _ = 1 := sum_single hj 1
    rw [hs,Nat.mod_eq_of_lt (show 1<q by omega)]
  · intro i hi
    rw [hread i hi]
    exact diff_lit _ _ _

theorem literal_rank_iff_collision {q n m : Nat} (hq : 3≤q) (A : Nat→Nat→Nat) :
    (∃ W, LitPoint q n m A W) ↔
      ∃ x y : Nat→Bool, (∃ j, j<m ∧ x j ≠ y j) ∧
        (∀ r, r<n → weighted m (A r) (fun i => bit (x i)) % q =
          weighted m (A r) (fun i => bit (y i)) % q) := by
  constructor
  · rintro ⟨W,hW⟩
    exact ⟨xProj q W,yProj q W,project hq hW⟩
  · rintro ⟨x,y,⟨j,hj,hneq⟩,hcoll⟩
    exact ⟨liftW q m j x y,lift hq hj A x y hneq hcoll⟩

#print axioms lift
#print axioms project
#print axioms literal_rank_iff_collision

end ATG.GeoSISLift1095
