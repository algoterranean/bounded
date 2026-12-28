import Std
set_option autoImplicit false
namespace Cycle1162

abbrev Word (n : Nat) := Fin n → Bool

def threshold (x : Int) : Bool := decide (0 < x)

theorem threshold_positive_scale (x a : Int) (ha : 0 < a) :
    threshold (a*x) = threshold x := by
  unfold threshold
  by_cases hx : 0 < x
  · have h := Int.mul_pos ha hx
    simp [h,hx]
  · have hn : x ≤ 0 := Int.le_of_not_gt hx
    have h := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) hn
    have h' : ¬ 0 < a*x := Int.not_lt_of_ge h
    simp [hx,h']

def errorMask {n : Nat} (center actual : Word n) : Word n :=
  fun i => center i != actual i

def repair {n : Nat} (center error : Word n) : Word n :=
  fun i => center i != error i

theorem repair_exact {n : Nat} (center actual : Word n) :
    repair center (errorMask center actual) = actual := by
  funext i
  unfold repair errorMask
  cases center i <;> cases actual i <;> rfl

def weight {n : Nat} (w : Word n) : Nat :=
  ((List.ofFn w).filter id).length

def dist {n : Nat} (x y : Word n) : Nat := weight (errorMask x y)

theorem hamming_near_represented {n : Nat} (x y : Word n) (k : Nat)
    (h : dist x y ≤ k) :
    ∃ e : Word n, weight e ≤ k ∧ repair x e = y :=
  ⟨errorMask x y,h,repair_exact x y⟩

theorem repair_cover {n : Nat} (centers : List (Word n)) (actual : Word n) (k : Nat)
    (h : ∃ c ∈ centers, dist c actual ≤ k) :
    ∃ c ∈ centers, ∃ e : Word n, weight e ≤ k ∧ repair c e = actual := by
  obtain ⟨c,hc,hd⟩ := h
  exact ⟨c,hc,hamming_near_represented c actual k hd⟩

theorem sign_equality_iff (i j : Int) : threshold (1 - (i-j)*(i-j)) = true ↔ i=j := by
  unfold threshold
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    by_cases hij : i=j
    · exact hij
    · have ht : 1 ≤ (i-j)*(i-j) := by
        by_cases h1 : 1 ≤ i-j
        · have hh := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ i-j)
          omega
        · have h2 : 1 ≤ j-i := by omega
          have hh := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ j-i)
          have hh' : (j-i)*(j-i) = (i-j)*(i-j) := by
            have hs : j-i = -(i-j) := by omega
            rw [hs, Int.neg_mul_neg]
          omega
      omega
  · intro h; subst j; simp

-- Rank-three linearization of the equality sign matrix, with rational-free
-- integer coordinates. No claims on unknown ranks of actual proof strategies.
theorem equality_chart (i j : Int) :
    (1-j*j) + i*(2*j) + (i*i)*(-1) = 1 - (i-j)*(i-j) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.mul_one]
  have ha : i*j = j*i := Int.mul_comm _ _
  have hb : i*(2*j) = i*j+i*j := by
    rw [show (2:Int)*j=j+j by omega,Int.mul_add]
  omega

theorem chart_correct (i j : Int) :
    threshold ((1-j*j) + i*(2*j) + (i*i)*(-1)) = true ↔ i=j := by
  rw [equality_chart]
  exact sign_equality_iff i j

#print axioms threshold_positive_scale
#print axioms repair_exact
#print axioms hamming_near_represented
#print axioms repair_cover
#print axioms sign_equality_iff
#print axioms equality_chart
#print axioms chart_correct
end Cycle1162
