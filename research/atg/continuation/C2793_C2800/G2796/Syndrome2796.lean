import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Fintype.Prod

namespace ATG.Syndrome2796

variable {α β σ κ W : Type*}

def matchBit [DecidableEq σ] (L:α→σ) (R:β→σ) (a:α)(b:β) : Bool :=
  decide (L a = R b)

/-- Two complete complementary raw checker projections force the separator,
    regardless of the proof or interpolation algorithm. -/
theorem forced_separator (f I : α → Bool)
    (pos : ∀ x, f x=true → I x=true)
    (neg : ∀ x, f x=false → I x=false) : I=f := by
  funext x
  cases h:f x
  · exact neg x h
  · exact pos x h

/-- Once a distinct common syndrome is represented on each side, the
    chosen physical assignments cut out an identity minor. -/
theorem minor [DecidableEq σ] [DecidableEq κ] (L:α→σ)(R:β→σ)
    (s:κ→σ) (hs:Function.Injective s) (x:κ→α)(y:κ→β)
    (hx:∀i,L (x i)=s i)(hy:∀i,R (y i)=s i)
    (i j:κ) : matchBit L R (x i) (y j) = decide (i=j) := by
  classical
  unfold matchBit
  rw [hx,hy]
  by_cases h:i=j
  · subst j; simp
  · have h' : s i ≠ s j := fun e=>h (hs e)
    simp [h,h']

/-- More directly than a flattening determinant, every exact finite-field or
    rational factorization factors the same identity minor. -/
theorem factor_width {F:Type*} [Field F] [Fintype κ] [Fintype W]
    [DecidableEq κ] [DecidableEq σ] (L:α→σ)(R:β→σ)
    (s:κ→σ) (hs:Function.Injective s) (x:κ→α)(y:κ→β)
    (hx:∀i,L (x i)=s i)(hy:∀i,R (y i)=s i)
    (A:α→W→F)(B:W→β→F)
    (hf:∀a b, (∑ k:W,A a k*B k b)=(if L a=R b then 1 else 0)) :
    Fintype.card κ ≤ Fintype.card W := by
  classical
  let U : Matrix κ W F := fun i k=>A (x i) k
  let V : Matrix W κ F := fun k j=>B k (y j)
  have he : U*V = (1:Matrix κ κ F) := by
    ext i j
    change (∑ k:W,A (x i) k * B k (y j)) = _
    rw [hf,hx,hy,Matrix.one_apply]
    by_cases h:i=j
    · subst j; simp
    · have h' : s i ≠ s j := fun h0=>h (hs h0)
      simp [h,h']
  have hc : U.mulVecLin.comp V.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul,he,Matrix.mulVecLin_one]
  have hi : Function.Injective V.mulVecLin := by
    intro a b hab
    have hh := congrArg U.mulVecLin hab
    change (U.mulVecLin.comp V.mulVecLin) a = (U.mulVecLin.comp V.mulVecLin) b at hh
    rw [hc] at hh
    exact hh
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_pi] using hh

theorem tensor_minor [DecidableEq σ] [DecidableEq κ]
    (L:α→σ)(R:β→σ)(s:κ→σ)(hs:Function.Injective s)
    (x:κ→α)(y:κ→β)(hx:∀i,L (x i)=s i)(hy:∀i,R (y i)=s i)
    (i j:κ × κ) :
    (matchBit L R (x i.1) (y j.1) && matchBit L R (x i.2) (y j.2)) =
    decide (i=j) := by
  rw [minor L R s hs x y hx hy,minor L R s hs x y hx hy]
  simp [Prod.ext_iff]

/-- Explicit arithmetic part of the all-r-subset union bound, once the
    Gaussian subspace count gives the stated exponent. -/
theorem union_bound_exponent (r t : Nat) (h : 2*r+1≤t*(t-1)) :
    2^(2*r) < 2^(t*(t-1)) := by
  apply Nat.pow_lt_pow_right (by decide)
  omega

#print axioms forced_separator
#print axioms minor
#print axioms factor_width
#print axioms tensor_minor
#print axioms union_bound_exponent
end ATG.Syndrome2796
