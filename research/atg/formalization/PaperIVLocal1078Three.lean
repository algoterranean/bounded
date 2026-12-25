import PaperIVLocal1078Matched
import FivePowerPath

/-! PI987 tame three-local critical line system: actual homogeneous
constraints are equivalent to one iterated square root. The reduction
uses no assumed affine chart. -/
namespace ATG.PaperIVLocal1078
open ATG.PaperIVLocal1077
open ATG.BilinearPath
open ATG.FivePowerDegree ATG.FivePowerPath
variable {K : Type*} [Field K]

def copyRow (x y : Line K) : Prop := x.u*y.v=x.v*y.u

def threeRow (x y z : Line K) : Prop :=
  z.u*x.v*y.v=z.v*x.u*y.u

def lastRow (x y : Line K) (a : K) : Prop := x.u*y.u=a*x.v*y.v

def squarePlane (x : Line K) : Plane K :=
  ⟨x.u^2,x.u*x.v,x.v^2,x.nonzero.imp (pow_ne_zero 2) (fun h => Or.inr (pow_ne_zero 2 h))⟩

theorem square_link (x : Line K) : Link x (squarePlane x) := by
  unfold Link squarePlane
  constructor <;> ring

theorem three_to_bridge (x y z : Line K) (he : copyRow x y)
    (hr : threeRow x y z) : Bridge (squarePlane x) z := by
  obtain ⟨s,hs,hu,hv⟩ := collinear_scale x y he
  unfold threeRow at hr
  rw [hu,hv] at hr
  have h : s*(z.u*x.v^2-z.v*x.u^2)=0 := by linear_combination hr
  have ht := (mul_eq_zero.mp h).resolve_left hs
  unfold Bridge squarePlane
  dsimp only
  linear_combination -ht

theorem three_to_last (x y : Line K) (a : K) (he : copyRow x y)
    (hr : lastRow x y a) : (squarePlane x).w0=a*(squarePlane x).w2 := by
  obtain ⟨s,hs,hu,hv⟩ := collinear_scale x y he
  unfold lastRow at hr
  rw [hu,hv] at hr
  have h : s*(x.u^2-a*x.v^2)=0 := by linear_combination hr
  have ht := (mul_eq_zero.mp h).resolve_left hs
  unfold squarePlane
  dsimp only
  linear_combination ht

/-- n+1 blocks, each a pair of projective lines linked by equality,
with n actual ternary recurrence rows and one final binary row. -/
def ThreePoint (K : Type*) [Field K] (n : Nat) (a : K) : Prop :=
  ∃ x y : Nat→Line K,
    (∀ i≤n, copyRow (x i) (y i)) ∧
    (∀ i<n, threeRow (x i) (y i) (x (i+1))) ∧
    lastRow (x n) (y n) a

theorem three_point_root (n : Nat) (a : K) (ha : a≠0) :
    ThreePoint K n a ↔ ∃ r : K, r^(2^(n+1))=a := by
  constructor
  · rintro ⟨x,y,he,hr,ht⟩
    have hp := homogeneous_path_root x (fun i => squarePlane (x i)) n a ha
      (fun i _ => square_link (x i))
      (fun i hi => three_to_bridge (x i) (y i) (x (i+1)) (he i (Nat.le_of_lt hi)) (hr i hi))
      (three_to_last (x n) (y n) a (he n (Nat.le_refl n)) ht)
    exact ⟨(x 0).u/(x 0).v,hp⟩
  · rintro ⟨r,hr⟩
    refine ⟨lineOf r,lineOf r,fun i _ => ?_,fun i _ => ?_,?_⟩
    · unfold copyRow
      ring
    · unfold threeRow lineOf
      simp only [one_mul,mul_one]
      rw [←pow_add,pow_succ]
      ring
    · unfold lastRow lineOf
      simp only [mul_one]
      rw [←pow_add,←two_mul,Nat.mul_comm]
      exact hr

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem three_degree_divisibility [CharP K 5] [Fintype K]
    (n d : Nat) (hc : Fintype.card K=5^d) (h : ThreePoint K n 2) :
    2^(n+1) ∣ d := by
  have h2 := (characteristic_five_constants K).1
  obtain ⟨r,hr⟩ := (three_point_root n 2 h2).mp h
  exact two_root_degree_dvd (n+1) d hc hr

theorem three_degree_lower [CharP K 5] [Fintype K]
    (n d : Nat) (hc : Fintype.card K=5^d) (hd : 0<d) (h : ThreePoint K n 2) :
    2^(n+1)≤d := Nat.le_of_dvd hd (three_degree_divisibility n d hc h)

theorem three_witness (n : Nat) : ThreePoint (WitnessField n) n 2 :=
  (three_point_root n 2 (characteristic_five_constants (WitnessField n)).1).mpr
    ⟨AdjoinRoot.root (polynomial n),witness_binomial_root n⟩

theorem three_exact_card (n : Nat) :
    Fintype.card (WitnessField n)=5^(2^(n+1)) ∧ ThreePoint (WitnessField n) n 2 :=
  ⟨witness_card n,three_witness n⟩

#print axioms square_link
#print axioms three_to_bridge
#print axioms three_to_last
#print axioms three_point_root
#print axioms three_degree_divisibility
#print axioms three_degree_lower
#print axioms three_witness
#print axioms three_exact_card
end ATG.PaperIVLocal1078
