import Std
namespace L2134

-- Correcting a coefficient copy outside all declared dependencies leaves
-- the actually observed seed-local data unchanged.
theorem disjoint_dependencies {A : Type} (old new : Nat → A)
    (piv : Nat → Prop) (tag : List Nat)
    (hdis : ∀ i ∈ tag, ¬ piv i)
    (hfix : ∀ i, ¬ piv i → old i = new i) :
    tag.map old = tag.map new := by
  induction tag with
  | nil => rfl
  | cons i tag ih =>
    have hi : ¬ piv i := hdis i (by simp)
    have ht : ∀ j ∈ tag, ¬ piv j := by intro j hj; exact hdis j (by simp [hj])
    simp [hfix i hi, ih ht]

-- Finite masses doubled to avoid denominators. If a random-replacement
-- hybrid has discrepancy <= 2*eta per stage, its total bound adds.
theorem hybrid_step (b0 b1 x0 x1 eps : Int)
    (h0lo : -2*eps ≤ 2*x0-b0) (h0hi : 2*x0-b0 ≤ 2*eps)
    (h1lo : -2*eps ≤ 2*x1-b1) (h1hi : 2*x1-b1 ≤ 2*eps) :
    -4*eps ≤ 2*(b0-x0+x1)-(b0+b1) ∧
      2*(b0-x0+x1)-(b0+b1) ≤ 4*eps := by omega

theorem hybrid_add (a b c e f : Int)
    (h1 : -e ≤ a-b ∧ a-b ≤ e)
    (h2 : -f ≤ b-c ∧ b-c ≤ f) :
    -(e+f) ≤ a-c ∧ a-c ≤ e+f := by omega

-- At most r coordinate matching tests. Original final actual mass zero;
-- after random fingerprint substitution it is permitted a bounded mass.
-- Integer recursion accounts for the matching discrepancy at each step.
theorem pivot_matching (p : Nat → Int) (r : Nat) (eps : Int)
    (hs : ∀ i < r, p i ≤ 2*p (i+1)+2*eps) (he : 0 ≤ eps) :
    p 0 ≤ (2^r : Nat)*(p r+2*eps) := by
  induction r with
  | zero => simp; omega
  | succ r ih =>
    have h0 := ih (fun i h => hs i (by omega))
    have hstep := hs r (by omega)
    have hh : p r+2*eps ≤ 2*(p (r+1)+2*eps) := by omega
    have hz : 0 ≤ (2^r : Nat) := Nat.zero_le _
    have hm := Int.mul_le_mul_of_nonneg_left hh (by omega : (0:Int) ≤ (2^r : Nat))
    exact Int.le_trans h0 (by simpa [Nat.pow_succ, Int.mul_assoc] using hm)

-- Per-reserve success probability is a product of fractions, not an
-- additive touched count. Equal group sizes modeled by integer products.
theorem reserve_product_lower (unread : List Nat) (low : Nat)
    (h : ∀ x ∈ unread, low ≤ x) :
    low ^ unread.length ≤ unread.foldl Nat.mul 1 := by
  have aux : ∀ L : List Nat, ∀ acc : Nat,
      (∀ x ∈ L, low ≤ x) → acc * low ^ L.length ≤ L.foldl Nat.mul acc := by
    intro L
    induction L with
    | nil => intro acc _; simp
    | cons x L ih =>
      intro acc hh
      have hx : low ≤ x := hh x (by simp)
      have ht : ∀ y ∈ L, low ≤ y := by intro y hy; exact hh y (by simp [hy])
      have h1 : acc*low ≤ acc*x := Nat.mul_le_mul_left acc hx
      have h2 := Nat.mul_le_mul_right (low^L.length) h1
      have h3 := ih (acc*x) ht
      exact Nat.le_trans (by simpa [List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2) h3
  simpa using aux unread 1 h

#print axioms disjoint_dependencies
#print axioms hybrid_step
#print axioms hybrid_add
#print axioms pivot_matching
#print axioms reserve_product_lower
end L2134
