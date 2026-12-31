import FieldDescent3615
namespace R3621
open scoped BigOperators
variable {F K I : Type*} [Field F] [Ring K] [Algebra F K] [Nontrivial K]

/-- No commutativity of K, no multiplicativity of the functional. -/
theorem normalized_ring_functional : ∃ l : K →ₗ[F] F, l 1 = 1 := by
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

/-- Finite-span recombination works even if L does not preserve the span. -/
theorem operator_recombine [Fintype I] (l : K →ₗ[F] F) (L : K →ₗ[F] K)
    (b : I → K) (z : I → F) (p : K) (h : p = ∑ i, z i • b i) :
    l (L p) = ∑ i, z i * l (L (b i)) := by
  rw [h, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp

theorem left_recombine [Fintype I] (l : K →ₗ[F] F) (a : K)
    (b : I → K) (z : I → F) (p : K) (h : p = ∑ i, z i • b i) :
    l (a*p) = ∑ i, z i * l (a*b i) := by
  rw [h, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_smul_comm, map_smul]
  rfl

theorem right_recombine [Fintype I] (l : K →ₗ[F] F) (a : K)
    (b : I → K) (z : I → F) (p : K) (h : p = ∑ i, z i • b i) :
    l (p*a) = ∑ i, z i * l (b i*a) := by
  rw [h, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_mul_assoc, map_smul]
  rfl

end R3621
#print axioms R3621.normalized_ring_functional
#print axioms R3621.operator_recombine
#print axioms R3621.left_recombine
#print axioms R3621.right_recombine
