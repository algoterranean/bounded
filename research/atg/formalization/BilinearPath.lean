import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Actual field-valued homogeneous coordinates for the PI1016 d=2 block.
   This proves local projective incidence, boundary exclusion and the affine
   tower identity. Irreducibility, intersection degree and model proof separate. -/
namespace ATG.BilinearPath
variable {K : Type*} [Field K]

structure Line (K : Type*) [Zero K] where
  u : K
  v : K
  nonzero : u ≠ 0 ∨ v ≠ 0

structure Plane (K : Type*) [Zero K] where
  w0 : K
  w1 : K
  w2 : K
  nonzero : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0

def Link (x : Line K) (y : Plane K) : Prop :=
  x.v * y.w0 = x.u * y.w1 ∧ x.v * y.w1 = x.u * y.w2

def Bridge (y : Plane K) (z : Line K) : Prop :=
  z.v * y.w0 = z.u * y.w2

theorem v_zero (x : Line K) (y : Plane K) (h : Link x y) (hv : x.v = 0) :
    y.w0 ≠ 0 ∧ y.w1 = 0 ∧ y.w2 = 0 := by
  have hu : x.u ≠ 0 := x.nonzero.resolve_right (by simp [hv])
  have h1 : x.u * y.w1 = 0 := by simpa [hv] using h.1.symm
  have h2 : x.u * y.w2 = 0 := by simpa [hv] using h.2.symm
  have h1' := (mul_eq_zero.mp h1).resolve_left hu
  have h2' := (mul_eq_zero.mp h2).resolve_left hu
  exact ⟨y.nonzero.resolve_right (by simp [h1', h2']), h1', h2'⟩

theorem u_zero (x : Line K) (y : Plane K) (h : Link x y) (hu : x.u = 0) :
    y.w0 = 0 ∧ y.w1 = 0 ∧ y.w2 ≠ 0 := by
  have hv : x.v ≠ 0 := x.nonzero.resolve_left (by simp [hu])
  have h0 : x.v * y.w0 = 0 := by simpa [hu] using h.1
  have h1 : x.v * y.w1 = 0 := by simpa [hu] using h.2
  have h0' := (mul_eq_zero.mp h0).resolve_left hv
  have h1' := (mul_eq_zero.mp h1).resolve_left hv
  exact ⟨h0', h1', (y.nonzero.resolve_left (by simp [h0'])).resolve_left (by simp [h1'])⟩

theorem w2_nonzero (x : Line K) (y : Plane K) (h : Link x y) (hv : x.v ≠ 0) :
    y.w2 ≠ 0 := by
  intro hz
  have h1 : x.v * y.w1 = 0 := by simpa [hz] using h.2
  have h1' := (mul_eq_zero.mp h1).resolve_left hv
  have h0 : x.v * y.w0 = 0 := by simpa [h1'] using h.1
  have h0' := (mul_eq_zero.mp h0).resolve_left hv
  exact (y.nonzero.resolve_left (fun k => k h0')).resolve_left (fun k => k h1') hz

theorem w0_nonzero (x : Line K) (y : Plane K) (h : Link x y) (hu : x.u ≠ 0) :
    y.w0 ≠ 0 := by
  intro hz
  have h1 : x.u * y.w1 = 0 := by simpa [hz] using h.1.symm
  have h1' := (mul_eq_zero.mp h1).resolve_left hu
  have h2 : x.u * y.w2 = 0 := by simpa [h1'] using h.2.symm
  have h2' := (mul_eq_zero.mp h2).resolve_left hu
  exact (y.nonzero.resolve_left (fun k => k hz)).resolve_left (fun k => k h1') h2'

theorem ends_nonzero (x : Line K) (y : Plane K) (h : Link x y) :
    y.w0 ≠ 0 ∨ y.w2 ≠ 0 := by
  exact x.nonzero.imp (w0_nonzero x y h) (w2_nonzero x y h)

theorem link_power (x : Line K) (y : Plane K) (h : Link x y) :
    x.v^2 * y.w0 = x.u^2 * y.w2 := by
  calc
    x.v^2 * y.w0 = x.v * (x.v * y.w0) := by ring
    _ = x.v * (x.u * y.w1) := by rw [h.1]
    _ = x.u * (x.v * y.w1) := by ring
    _ = x.u * (x.u * y.w2) := by rw [h.2]
    _ = x.u^2 * y.w2 := by ring

theorem link_ratio (x : Line K) (y : Plane K) (h : Link x y) (hv : x.v ≠ 0) :
    y.w0 / y.w2 = (x.u / x.v)^2 := by
  have hw := w2_nonzero x y h hv
  rw [div_pow]
  apply (div_eq_div_iff hw (pow_ne_zero 2 hv)).mpr
  simpa only [mul_comm] using link_power x y h

theorem bridge_v_zero_iff (x z : Line K) (y : Plane K)
    (h : Link x y) (hb : Bridge y z) :
    x.v = 0 ↔ z.v = 0 := by
  change z.v * y.w0 = z.u * y.w2 at hb
  constructor
  · intro hx
    obtain ⟨h0, _, h2⟩ := v_zero x y h hx
    exact (mul_eq_zero.mp (by simpa [h2] using hb)).resolve_right h0
  · intro hz
    by_contra hx
    have h2 := w2_nonzero x y h hx
    have hu : z.u ≠ 0 := z.nonzero.resolve_right (by simp [hz])
    exact (mul_ne_zero hu h2) (by simpa [hz] using hb.symm)

theorem bridge_u_zero_iff (x z : Line K) (y : Plane K)
    (h : Link x y) (hb : Bridge y z) :
    x.u = 0 ↔ z.u = 0 := by
  change z.v * y.w0 = z.u * y.w2 at hb
  constructor
  · intro hx
    obtain ⟨h0, _, h2⟩ := u_zero x y h hx
    exact (mul_eq_zero.mp (by simpa [h0] using hb.symm)).resolve_right h2
  · intro hz
    by_contra hx
    have h0 := w0_nonzero x y h hx
    have hv : z.v ≠ 0 := z.nonzero.resolve_left (by simp [hz])
    exact (mul_ne_zero hv h0) (by simpa [hz] using hb)

theorem bridge_ratio (x z : Line K) (y : Plane K)
    (h : Link x y) (hb : Bridge y z) (hv : x.v ≠ 0) :
    z.u / z.v = (x.u / x.v)^2 := by
  have hzv : z.v ≠ 0 := fun hzero => hv ((bridge_v_zero_iff x z y h hb).mpr hzero)
  have hw := w2_nonzero x y h hv
  calc
    z.u / z.v = y.w0 / y.w2 := by
      apply (div_eq_div_iff hzv hw).mpr
      simpa [mul_comm] using hb.symm
    _ = (x.u / x.v)^2 := link_ratio x y h hv

theorem terminal_chart (x : Line K) (y : Plane K) (h : Link x y)
    (a : K) (ha : a ≠ 0) (ht : y.w0 = a * y.w2) :
    x.u ≠ 0 ∧ x.v ≠ 0 := by
  constructor
  · intro hx
    obtain ⟨h0, _, h2⟩ := u_zero x y h hx
    exact mul_ne_zero ha h2 (by simpa [h0] using ht.symm)
  · intro hx
    obtain ⟨h0, _, h2⟩ := v_zero x y h hx
    exact h0 (by simpa [h2] using ht)

theorem terminal_ratio (x : Line K) (y : Plane K) (h : Link x y)
    (a : K) (ha : a ≠ 0) (ht : y.w0 = a * y.w2) :
    (x.u/x.v)^2 = a := by
  have hv := (terminal_chart x y h a ha ht).2
  have hw := w2_nonzero x y h hv
  rw [←link_ratio x y h hv, ht]
  exact mul_div_cancel_right₀ a hw

theorem binary_terminal (x : Line K) (y : Plane K) (z : Line K) (h : Link x y)
    (a b : K) (hab : a ≠ b)
    (hs : (y.w0-a*y.w2)*z.u=0) (ht : (y.w0-b*y.w2)*z.v=0) :
    (y.w0=a*y.w2 ∧ z.v=0) ∨ (y.w0=b*y.w2 ∧ z.u=0) := by
  have sep : ¬ (y.w0=a*y.w2 ∧ y.w0=b*y.w2) := by
    rintro ⟨hA,hB⟩
    have he : (a-b)*y.w2=0 := by rw [sub_mul, ←hA, ←hB, sub_self]
    have hw := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab)
    have hw0 : y.w0=0 := by simpa [hw] using hA
    exact (ends_nonzero x y h).elim (fun k => k hw0) (fun k => k hw)
  rcases z.nonzero with hu | hv
  · have hA := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hu)
    have hB : y.w0-b*y.w2 ≠ 0 := fun hz => sep ⟨hA, sub_eq_zero.mp hz⟩
    exact Or.inl ⟨hA, (mul_eq_zero.mp ht).resolve_left hB⟩
  · have hB := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hv)
    have hA : y.w0-a*y.w2 ≠ 0 := fun hz => sep ⟨sub_eq_zero.mp hz,hB⟩
    exact Or.inr ⟨hB, (mul_eq_zero.mp hs).resolve_left hA⟩

theorem chain_power (z : Nat → K) (n : Nat) (h : ∀ i<n, z (i+1) = z i ^ 2) :
    z n = z 0 ^ (2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))]
    rw [←pow_mul, pow_succ]

theorem terminal_tower (z : Nat → K) (n : Nat) (a : K)
    (h : ∀ i<n, z (i+1) = z i ^ 2) (ht : z n ^ 2 = a) :
    z 0 ^ (2^(n+1)) = a := by
  rw [pow_succ, pow_mul, ←chain_power z n h]
  exact ht


/-- A complete homogeneous path, not a supplied affine normalization, forces a
root of the advertised degree-2^(n+1) binomial in its own coordinate field. -/
theorem homogeneous_path_root (x : Nat → Line K) (y : Nat → Plane K)
    (n : Nat) (a : K) (ha : a ≠ 0)
    (hl : ∀ i≤n, Link (x i) (y i))
    (hb : ∀ i<n, Bridge (y i) (x (i+1)))
    (ht : (y n).w0 = a*(y n).w2) :
    ((x 0).u / (x 0).v) ^ (2^(n+1)) = a := by
  have endv := (terminal_chart (x n) (y n) (hl n (Nat.le_refl n)) a ha ht).2
  have forward : ∀ k i : Nat, i+k ≤ n → (x i).v=0 → (x (i+k)).v=0 := by
    intro k
    induction k with
    | zero => intro i hi hz; simpa using hz
    | succ k ih =>
      intro i hi hz
      have hprev : i+k ≤ n := by omega
      have hlt : i+k < n := by omega
      have hzero := ih i hprev hz
      have step := (bridge_v_zero_iff (x (i+k)) (x (i+k+1)) (y (i+k))
        (hl (i+k) hprev) (hb (i+k) hlt)).mp hzero
      simpa only [Nat.add_succ] using step
  have allv : ∀ i≤n, (x i).v ≠ 0 := by
    intro i hi hz
    have hn : i+(n-i)=n := by omega
    have hf := forward (n-i) i (by omega) hz
    rw [hn] at hf
    exact endv hf
  apply terminal_tower (fun i => (x i).u / (x i).v) n a
  · intro i hi
    exact bridge_ratio (x i) (x (i+1)) (y i) (hl i (Nat.le_of_lt hi))
      (hb i hi) (allv i (Nat.le_of_lt hi))
  · exact terminal_ratio (x n) (y n) (hl n (Nat.le_refl n)) a ha ht

theorem pure_binary_path_root (x : Nat → Line K) (y : Nat → Plane K)
    (z : Line K) (n : Nat) (a b : K) (ha : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (hl : ∀ i≤n, Link (x i) (y i))
    (hb : ∀ i<n, Bridge (y i) (x (i+1)))
    (hs : ((y n).w0-a*(y n).w2)*z.u=0)
    (ht : ((y n).w0-b*(y n).w2)*z.v=0) :
    ((x 0).u / (x 0).v) ^ (2^(n+1)) = a ∨
    ((x 0).u / (x 0).v) ^ (2^(n+1)) = b := by
  rcases binary_terminal (x n) (y n) z (hl n (Nat.le_refl n)) a b hab hs ht with hA | hB
  · exact Or.inl (homogeneous_path_root x y n a ha hl hb hA.1)
  · exact Or.inr (homogeneous_path_root x y n b hb0 hl hb hB.1)


/-- Literal affine-coordinate lift of a root into the homogeneous path. -/
def lineOf (r : K) (i : Nat) : Line K :=
  ⟨r^(2^i),1,Or.inr one_ne_zero⟩

def planeOf (r : K) (i : Nat) : Plane K :=
  ⟨(r^(2^i))^2,r^(2^i),1,Or.inr (Or.inr one_ne_zero)⟩

theorem lift_link (r : K) (i : Nat) : Link (lineOf r i) (planeOf r i) := by
  unfold Link lineOf planeOf
  constructor <;> simp [pow_two]

theorem lift_bridge (r : K) (i : Nat) : Bridge (planeOf r i) (lineOf r (i+1)) := by
  unfold Bridge lineOf planeOf
  simp only [one_mul, mul_one]
  rw [←pow_mul, pow_succ]

theorem lift_terminal (r : K) (n : Nat) (a : K) (hr : r^(2^(n+1))=a) :
    (planeOf r n).w0 = a*(planeOf r n).w2 := by
  simpa only [planeOf, mul_one, pow_succ (2 : Nat) n, pow_mul] using hr

theorem path_exists_iff (n : Nat) (a : K) (ha : a ≠ 0) :
    (∃ x : Nat → Line K, ∃ y : Nat → Plane K,
      (∀ i≤n, Link (x i) (y i)) ∧
      (∀ i<n, Bridge (y i) (x (i+1))) ∧
      (y n).w0 = a*(y n).w2)
     ↔ ∃ r : K, r^(2^(n+1))=a := by
  constructor
  · rintro ⟨x,y,hl,hb,ht⟩
    exact ⟨(x 0).u/(x 0).v, homogeneous_path_root x y n a ha hl hb ht⟩
  · rintro ⟨r,hr⟩
    exact ⟨lineOf r,planeOf r,fun i _ => lift_link r i,
      fun i _ => lift_bridge r i,lift_terminal r n a hr⟩

theorem pure_binary_path_exists_iff (n : Nat) (a b : K)
    (ha : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    (∃ x : Nat → Line K, ∃ y : Nat → Plane K, ∃ z : Line K,
      (∀ i≤n, Link (x i) (y i)) ∧
      (∀ i<n, Bridge (y i) (x (i+1))) ∧
      ((y n).w0-a*(y n).w2)*z.u=0 ∧
      ((y n).w0-b*(y n).w2)*z.v=0)
     ↔ ∃ r : K, r^(2^(n+1))=a ∨ r^(2^(n+1))=b := by
  constructor
  · rintro ⟨x,y,z,hl,hb,hs,ht⟩
    exact ⟨(x 0).u/(x 0).v,pure_binary_path_root x y z n a b ha hb0 hab hl hb hs ht⟩
  · rintro ⟨r,hr⟩
    rcases hr with hr | hr
    · refine ⟨lineOf r,planeOf r,⟨1,0,Or.inl one_ne_zero⟩,
        fun i _ => lift_link r i,fun i _ => lift_bridge r i,?_,?_⟩
      · rw [lift_terminal r n a hr]
        simp
      · simp
    · refine ⟨lineOf r,planeOf r,⟨0,1,Or.inr one_ne_zero⟩,
        fun i _ => lift_link r i,fun i _ => lift_bridge r i,?_,?_⟩
      · simp
      · rw [lift_terminal r n b hr]
        simp

#print axioms lift_link
#print axioms lift_bridge
#print axioms lift_terminal
#print axioms path_exists_iff
#print axioms pure_binary_path_exists_iff
#print axioms homogeneous_path_root
#print axioms pure_binary_path_root
#print axioms v_zero
#print axioms u_zero
#print axioms w2_nonzero
#print axioms w0_nonzero
#print axioms ends_nonzero
#print axioms link_power
#print axioms link_ratio
#print axioms bridge_v_zero_iff
#print axioms bridge_u_zero_iff
#print axioms bridge_ratio
#print axioms terminal_chart
#print axioms terminal_ratio
#print axioms binary_terminal
#print axioms chain_power
#print axioms terminal_tower
end ATG.BilinearPath
