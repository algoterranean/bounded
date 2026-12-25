import PaperIVLocal1077Cycles
import FivePowerPath

/-! Sharp two-local P¹ field degree and the existing mixed P¹/P² family.
The two rows have the exact same pair of factor labels and an SDR assigning
one to either factor. Their actual homogeneous point relation is equivalent
to a literal monic quadratic root. -/
namespace ATG.PaperIVLocal1077
open ATG.BilinearPath (Line)
variable {K : Type*} [Field K]

def equalityRow : Mat K := ⟨0,1,-1,0⟩

def quadraticRow (b c : K) : Mat K := ⟨1,b,0,c⟩

theorem equalityRow_iff (x y : Line K) :
    row equalityRow x y ↔ proportional x y := by
  unfold row equalityRow proportional
  dsimp only
  constructor <;> intro h <;> linear_combination h

/-- Two parallel actual rows, no presumed affine chart; they have a point
exactly when the monic quadratic has a scalar root. -/
theorem two_rows_iff (b c : K) :
    (∃ x y : Line K, row equalityRow x y ∧ row (quadraticRow b c) x y) ↔
    ∃ r : K, r^2+b*r+c=0 := by
  constructor
  · rintro ⟨x,y,he,hq⟩
    obtain ⟨t,ht,hu,hv⟩ := collinear_scale x y ((equalityRow_iff x y).mp he)
    unfold row quadraticRow at hq
    dsimp only at hq
    rw [hu,hv] at hq
    have h : t*(x.u^2+b*x.u*x.v+c*x.v^2)=0 := by linear_combination hq
    have h' := (mul_eq_zero.mp h).resolve_left ht
    have hx : x.v≠0 := by
      intro hz
      have hu' : x.u≠0 := x.nonzero.resolve_right (by simp [hz])
      exact (pow_ne_zero 2 hu') (by simpa [hz] using h')
    refine ⟨x.u/x.v,?_⟩
    field_simp
    linear_combination h'
  · rintro ⟨r,hr⟩
    let x : Line K := ⟨r,1,Or.inr one_ne_zero⟩
    refine ⟨x,x,(equalityRow_iff x x).mpr (by unfold proportional; ring),?_⟩
    unfold row quadraticRow x
    dsimp only
    linear_combination hr

open ATG.FivePowerPath
open ATG.FivePowerQuotient (F5)
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem F5_nonsquare_two : ¬ ∃ r : F5, r^2=2 := by decide

theorem sharp_no_base :
    ¬ ∃ x y : Line F5, row equalityRow x y ∧ row (quadraticRow 0 (-2)) x y := by
  intro h
  obtain ⟨r,hr⟩ := (two_rows_iff 0 (-2)).mp h
  apply F5_nonsquare_two
  exact ⟨r,by linear_combination hr⟩

theorem sharp_exists_quadratic :
    ∃ x y : Line (WitnessField 0),
      row equalityRow x y ∧ row (quadraticRow 0 (-2)) x y := by
  apply (two_rows_iff 0 (-2)).mpr
  refine ⟨AdjoinRoot.root (polynomial 0),?_⟩
  have hr := witness_binomial_root 0
  norm_num at hr
  exact by linear_combination hr

/-- One shared degree-two finite field solving the sharp example, whose
cardinality is literally 25 rather than an abstract field parameter. -/
theorem sharp_common_extension :
    Fintype.card (WitnessField 0)=25 ∧
    (∃ x y : Line (WitnessField 0),
      row equalityRow x y ∧ row (quadraticRow 0 (-2)) x y) := by
  exact ⟨by simpa using witness_card 0,sharp_exists_quadratic⟩

#print axioms equalityRow_iff
#print axioms two_rows_iff
#print axioms F5_nonsquare_two
#print axioms sharp_no_base
#print axioms sharp_exists_quadratic
#print axioms sharp_common_extension
end ATG.PaperIVLocal1077
