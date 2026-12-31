import FieldDescent3615
namespace R3621
open MvPolynomial
open scoped BigOperators
open ROOT3615
variable {F I σ : Type*} [Field F] [Fintype I] [Nonempty I]

/-- Arbitrary dense linear mixing of coefficient lanes; not required
    to be multiplication in any commutative coefficient field. -/
noncomputable def mix (M : I → I → F) (p : I → MvPolynomial σ F) (j : I) :=
  ∑ i, C (M j i) * p i

inductive VPC (A : Set (MvPolynomial σ F)) (v : I → F) :
    (I → MvPolynomial σ F) → Prop where
  | ax p : p ∈ A → VPC A v (fun j => C (v j) * p)
  | lin p q (M N : I → I → F) : VPC A v p → VPC A v q →
      VPC A v (fun j => mix M p j + mix N q j)
  | var p (x : σ) : VPC A v p → VPC A v (fun j => X x * p j)

theorem pc_scale {A : Set (MvPolynomial σ F)} {p : MvPolynomial σ F}
    (h : PC A p) (a : F) : PC A (C a * p) := by
  simpa using PC.lin p p a 0 h h

theorem pc_zero {A : Set (MvPolynomial σ F)} {p : MvPolynomial σ F}
    (h : PC A p) : PC A 0 := by
  simpa using pc_scale h 0

theorem pc_plus {A : Set (MvPolynomial σ F)} {p q : MvPolynomial σ F}
    (hp : PC A p) (hq : PC A q) : PC A (p+q) := by
  simpa using PC.lin p q 1 1 hp hq

theorem pc_sums {A : Set (MvPolynomial σ F)} (h0 : PC A 0)
    (s : Finset I) (p : I → MvPolynomial σ F)
    (hp : ∀ i, PC A (p i)) : PC A (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact pc_plus (hp i) ih

theorem pc_mix {A : Set (MvPolynomial σ F)} (M : I → I → F)
    (p : I → MvPolynomial σ F) (hp : ∀ i, PC A (p i)) (j : I) :
    PC A (mix M p j) := by
  classical
  exact pc_sums (pc_zero (hp (Classical.choice ‹Nonempty I›))) Finset.univ
    (fun i => C (M j i) * p i) (fun i => pc_scale (hp i) _)

theorem coordinate_pc {A : Set (MvPolynomial σ F)} {v : I → F}
    {p : I → MvPolynomial σ F} (h : VPC A v p) : ∀ j, PC A (p j) := by
  induction h with
  | ax p hp => intro j; exact pc_scale (PC.ax p hp) _
  | lin p q M N hp hq ihp ihq =>
    intro j; exact pc_plus (pc_mix M p ihp j) (pc_mix N q ihq j)
  | var p x hp ih => intro j; exact PC.var _ x (ih j)

/-- ANY nonzero constant terminal vector proves the scalar contradiction. -/
theorem vector_refutation_descends {A : Set (MvPolynomial σ F)} {v w : I → F}
    (h : VPC A v (fun j => C (w j))) (hn : ∃ j, w j ≠ 0) : PC A 1 := by
  obtain ⟨j,hj⟩ := hn
  have hv := coordinate_pc h j
  have hh := pc_scale hv (w j)⁻¹
  simpa [← C_mul, inv_mul_cancel₀ hj] using hh

theorem mix_coeff (M : I → I → F) (p : I → MvPolynomial σ F)
    (j : I) (m : σ →₀ ℕ) : coeff m (mix M p j) = ∑ i, M j i * coeff m (p i) := by
  classical
  simp [mix,coeff_sum]

theorem mix_no_new_monomial (M : I → I → F) (p : I → MvPolynomial σ F)
    (j : I) (m : σ →₀ ℕ) (h : ∀ i, coeff m (p i) = 0) :
    coeff m (mix M p j) = 0 := by
  rw [mix_coeff]
  simp [h]

end R3621
#print axioms R3621.pc_mix
#print axioms R3621.coordinate_pc
#print axioms R3621.vector_refutation_descends
#print axioms R3621.mix_coeff
#print axioms R3621.mix_no_new_monomial
