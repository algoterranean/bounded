import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Ring.Prod
namespace ATG.Projection2820
open MvPolynomial

variable {V R S : Type*} [CommRing R] [CommRing S]

/-- Literal PC rules with a degree ceiling on each new line. -/
inductive PC (Q : Set (MvPolynomial V R)) (d : Nat) : MvPolynomial V R → Prop
  | ax (p) : p ∈ Q → p.totalDegree ≤ d → PC Q d p
  | lin (a b : R) (p q) : PC Q d p → PC Q d q →
      (C a*p+C b*q).totalDegree ≤ d → PC Q d (C a*p+C b*q)
  | mul (i : V) (p) : PC Q d p → (X i*p).totalDegree ≤ d → PC Q d (X i*p)

theorem map_degree (f : R →+* S) (p : MvPolynomial V R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f p)

theorem map_monomials (f : R→+*S) (p : MvPolynomial V R) :
    (map f p).support.card ≤ p.support.card :=
  Finset.card_le_card (support_map_subset f p)

/-- Coefficient projection maps every actual PC inference to one inference
    over the projected ring, with no degree inflation. -/
theorem mapPC (f:R→+*S)(Q:Set (MvPolynomial V R))(d:Nat)(p:MvPolynomial V R)
    (h:PC Q d p) : PC (map f '' Q) d (map f p) := by
  induction h with
  | ax q hq hd => exact PC.ax _ ⟨q,hq,rfl⟩ (le_trans (map_degree f q) hd)
  | lin a b p q hp hq hd ihp ihq =>
    have hh := le_trans (map_degree f (C a*p+C b*q)) hd
    simp only [map_add,map_mul,map_C] at hh ⊢
    exact PC.lin _ _ _ _ ihp ihq hh
  | mul i p hp hd ih =>
    have hh := le_trans (map_degree f (X i*p)) hd
    simp only [map_mul,map_X] at hh ⊢
    exact PC.mul i _ ih hh

/-- BGIP ring refutation means any nonzero constant. In a product ring
    at least one component receives a nonzero constant contradiction. -/
theorem product_refutation (Q:Set (MvPolynomial V (R×S)))(d:Nat)(c:R×S)
    (hc:c≠0)(h:PC Q d (C c)) :
    (c.1≠0 ∧ PC (map (RingHom.fst R S) '' Q) d (C c.1)) ∨
    (c.2≠0 ∧ PC (map (RingHom.snd R S) '' Q) d (C c.2)) := by
  classical
  by_cases h0:c.1=0
  · have hn : c.2≠0 := by
      intro h1
      exact hc (Prod.ext h0 h1)
    exact Or.inr ⟨hn,by simpa using mapPC (RingHom.snd R S) Q d (C c) h⟩
  · exact Or.inl ⟨h0,by simpa using mapPC (RingHom.fst R S) Q d (C c) h⟩

/-- A nonzero field constant can be scaled to 1 using one PC linear step. -/
theorem scale_constant {F:Type*} [Field F] (Q:Set (MvPolynomial V F))(d:Nat)(c:F)
    (hc:c≠0)(h:PC Q d (C c)) : PC Q d 1 := by
  have hlin : C c⁻¹ * (C c : MvPolynomial V F) + C (0:F) * C c = 1 := by
    rw [← map_mul]
    simp [hc]
  have hh : (C c⁻¹ * (C c : MvPolynomial V F) + C 0*C c).totalDegree≤d := by
    rw [hlin]
    simp
  rw [←hlin]
  exact PC.lin _ _ _ _ h h hh

#print axioms map_degree
#print axioms map_monomials
#print axioms mapPC
#print axioms product_refutation
#print axioms scale_constant
end ATG.Projection2820
