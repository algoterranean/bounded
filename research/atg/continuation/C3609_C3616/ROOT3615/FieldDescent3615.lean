import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
namespace ROOT3615
open MvPolynomial
open scoped BigOperators
variable {F K σ : Type*} [Field F] [Field K] [Algebra F K]
noncomputable def proj (l : K →ₗ[F] F) (p : MvPolynomial σ K) :
    MvPolynomial σ F :=
  Finsupp.mapRange l l.map_zero p

@[simp] theorem coeff_proj (l : K →ₗ[F] F) (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (proj l p) = l (coeff m p) := rfl

theorem proj_support (l : K →ₗ[F] F) (p : MvPolynomial σ K) :
    (proj l p).support ⊆ p.support := by
  intro m hm
  rw [mem_support_iff] at hm ⊢
  intro h
  exact hm (by simp [h])

theorem proj_add (l : K →ₗ[F] F) (p q : MvPolynomial σ K) :
    proj l (p+q) = proj l p + proj l q := by
  ext m
  simp

theorem proj_scale (l : K →ₗ[F] F) (a : K) (p : MvPolynomial σ K) :
    proj l (C a * p) = proj (l.comp (LinearMap.mulLeft F a)) p := by
  ext m
  simp

theorem proj_base (l : K →ₗ[F] F) (p : MvPolynomial σ F) :
    proj l (MvPolynomial.map (algebraMap F K) p) = C (l 1) * p := by
  ext m
  simp only [coeff_proj, coeff_map, coeff_C_mul]
  have h : algebraMap F K (coeff m p) = coeff m p • (1 : K) := by
    simp [Algebra.smul_def]
  rw [h, map_smul]
  simp [mul_comm]

theorem proj_X (l : K →ₗ[F] F) (x : σ) (p : MvPolynomial σ K) :
    proj l (X x * p) = X x * proj l p := by
  classical
  ext m
  simp only [coeff_proj, coeff_X_mul']
  split <;> simp

theorem proj_one (l : K →ₗ[F] F) (h : l 1 = 1) :
    proj l (1 : MvPolynomial σ K) = 1 := by
  classical
  ext m
  simp only [coeff_proj, coeff_one]
  split <;> simp [h]

theorem proj_mul_base (l : K →ₗ[F] F) (p : MvPolynomial σ K) (q : MvPolynomial σ F) :
    proj l (p * MvPolynomial.map (algebraMap F K) q) = proj l p * q := by
  classical
  ext m
  simp only [coeff_proj, coeff_mul, coeff_map, map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have h : coeff x.1 p * algebraMap F K (coeff x.2 q) = coeff x.2 q • coeff x.1 p := by
    simp [Algebra.smul_def, mul_comm]
  rw [h, map_smul]
  simp [mul_comm]

theorem proj_sum {I : Type*} (l : K →ₗ[F] F) (s : Finset I)
    (p : I → MvPolynomial σ K) : proj l (∑ i ∈ s, p i) = ∑ i ∈ s, proj l (p i) := by
  ext m
  simp [coeff_sum]

/-- Projection of each multiplier preserves the exact NS identity, with the SAME base equations. -/
theorem ns_descent {I : Type*} (l : K →ₗ[F] F) (hl : l 1 = 1)
    (s : Finset I) (A : I → MvPolynomial σ F) (p : I → MvPolynomial σ K)
    (h : (∑ i ∈ s, p i * MvPolynomial.map (algebraMap F K) (A i)) = 1) :
    (∑ i ∈ s, proj l (p i) * A i) = 1 := by
  have hh := congrArg (proj l) h
  rw [proj_sum, proj_one l hl] at hh
  simp only [proj_mul_base] at hh
  exact hh

/-- Standard PC inference rules; PCR is PC with fixed dual-variable axioms. -/
inductive PC {R : Type*} [Field R] (A : Set (MvPolynomial σ R)) :
    MvPolynomial σ R → Prop
  | ax p : p ∈ A → PC A p
  | lin p q (a b : R) : PC A p → PC A q → PC A (C a * p + C b * q)
  | var p (x : σ) : PC A p → PC A (X x * p)

theorem pc_project (A : Set (MvPolynomial σ F)) (p : MvPolynomial σ K)
    (h : PC (MvPolynomial.map (algebraMap F K) '' A) p) :
    ∀ l : K →ₗ[F] F, PC A (proj l p) := by
  induction h with
  | ax p hp =>
    intro l
    obtain ⟨q,hq,rfl⟩ := hp
    rw [proj_base]
    have hq' := PC.ax q hq
    simpa using PC.lin q q (l 1) 0 hq' hq'
  | lin p q a b hp hq ihp ihq =>
    intro l
    rw [proj_add, proj_scale, proj_scale]
    simpa using PC.lin _ _ 1 1 (ihp (l.comp (LinearMap.mulLeft F a))) (ihq (l.comp (LinearMap.mulLeft F b)))
  | var p x hp ih =>
    intro l
    rw [proj_X]
    exact PC.var _ x (ih l)

theorem pc_descent (A : Set (MvPolynomial σ F)) (l : K →ₗ[F] F) (hl : l 1 = 1)
    (h : PC (MvPolynomial.map (algebraMap F K) '' A) 1) : PC A 1 := by
  simpa [proj_one l hl] using pc_project A 1 h l

/-- Every target coordinate of a coefficient-scaled line is a finite linear combination
of available source coordinate polynomials, using only the span of coefficients of that line. -/
theorem coordinate_recombine {I : Type*} [Fintype I]
    (l : K →ₗ[F] F) (a : K) (b : I → K)
    (p : MvPolynomial σ K) (q : I → MvPolynomial σ F)
    (h : ∀ m, coeff m p = ∑ i, coeff m (q i) • b i) :
    proj l (C a * p) = ∑ i, C (l (a*b i)) * q i := by
  classical
  ext m
  simp only [coeff_proj, coeff_C_mul, coeff_sum, h, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_smul_comm, map_smul]
  simp [mul_comm]

theorem normalized_functional : ∃ l : K →ₗ[F] F, l 1 = 1 := by
  classical
  let b := Module.Basis.ofVectorSpace F K
  have hne : b.repr (1 : K) ≠ 0 := by
    intro h
    have h' : b.repr (1 : K) = b.repr 0 := by simpa using h
    exact one_ne_zero (b.repr.injective h')
  have hi : ∃ i, b.repr (1 : K) i ≠ 0 := by
    by_contra! h
    exact hne (Finsupp.ext fun i => by simpa using h i)
  obtain ⟨i,hi⟩ := hi
  let f := b.coord i
  have hf : f 1 ≠ 0 := hi
  refine ⟨(f 1)⁻¹ • f, ?_⟩
  simpa using inv_mul_cancel₀ hf

theorem pc_descends_any_field (A : Set (MvPolynomial σ F))
    (h : PC (MvPolynomial.map (algebraMap F K) '' A) 1) : PC A 1 := by
  obtain ⟨l,hl⟩ := normalized_functional (F := F) (K := K)
  exact pc_descent A l hl h

theorem ns_descends_any_field {I : Type*} (s : Finset I)
    (A : I → MvPolynomial σ F) (p : I → MvPolynomial σ K)
    (h : (∑ i ∈ s, p i * MvPolynomial.map (algebraMap F K) (A i)) = 1) :
    ∃ q : I → MvPolynomial σ F,
      (∑ i ∈ s, q i * A i) = 1 ∧ ∀ i, (q i).support ⊆ (p i).support := by
  obtain ⟨l,hl⟩ := normalized_functional (F := F) (K := K)
  exact ⟨fun i => proj l (p i), ns_descent l hl s A p h, fun i => proj_support l (p i)⟩

#print axioms proj_support
#print axioms proj_X
#print axioms ns_descent
#print axioms pc_project
#print axioms pc_descent
#print axioms coordinate_recombine
#print axioms normalized_functional
#print axioms pc_descends_any_field
#print axioms ns_descends_any_field
end ROOT3615
