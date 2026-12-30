import Mathlib.Algebra.MvPolynomial.Degrees
namespace ATG.Saturation2846
open MvPolynomial
variable {V R : Type*} [CommRing R]

/-- Ordinary PC lines with an exact degree ceiling; no quotient by idempotent
variables in degree accounting. -/
inductive PC (Q : Set (MvPolynomial V R)) (d : Nat) : MvPolynomial V R → Prop
  | ax (p) : p ∈ Q → p.totalDegree ≤ d → PC Q d p
  | lin (a b : R) (p q) : PC Q d p → PC Q d q →
      (C a*p+C b*q).totalDegree ≤ d → PC Q d (C a*p+C b*q)
  | mul (i : V) (p) : PC Q d p → (X i*p).totalDegree ≤ d → PC Q d (X i*p)

/-- Any final span closed under permitted PC operations contains every
degree-bounded derivation. In the concrete algorithm the intersection
with lower-degree space is computed by degree-first elimination. -/
theorem saturated_contains (Q S : Set (MvPolynomial V R)) (d : Nat)
    (init : ∀ p∈Q,p.totalDegree≤d→p∈S)
    (linear : ∀ a b (p q : MvPolynomial V R),p∈S→q∈S→
       (C a*p+C b*q).totalDegree≤d→C a*p+C b*q∈S)
    (variableClosed : ∀ i (p : MvPolynomial V R),p∈S→
       (X i*p).totalDegree≤d→X i*p∈S)
    (p : MvPolynomial V R) (h : PC Q d p) : p∈S := by
  induction h with
  | ax p hq hd => exact init p hq hd
  | lin a b p q hp hq hd ihp ihq => exact linear a b p q ihp ihq hd
  | mul i p hp hd ih => exact variableClosed i p ih hd

theorem saturated_no_refutation (Q S : Set (MvPolynomial V R)) (d : Nat)
    (init : ∀ p∈Q,p.totalDegree≤d→p∈S)
    (linear : ∀ a b (p q : MvPolynomial V R),p∈S→q∈S→
       (C a*p+C b*q).totalDegree≤d→C a*p+C b*q∈S)
    (variableClosed : ∀ i (p : MvPolynomial V R),p∈S→
       (X i*p).totalDegree≤d→X i*p∈S)
    (hn : (1 : MvPolynomial V R) ∉ S) : ¬ PC Q d 1 := by
  intro h
  exact hn (saturated_contains Q S d init linear variableClosed 1 h)

/-- A set represented entirely by derivable generators and closed under
the stated span combination has genuine PC realizers, not semantic ideals. -/
theorem combine_derived (Q : Set (MvPolynomial V R)) (d : Nat)
    (a b : R) (p q : MvPolynomial V R)
    (hp : PC Q d p) (hq:PC Q d q)
    (hd:(C a*p+C b*q).totalDegree≤d) : PC Q d (C a*p+C b*q) :=
  PC.lin a b p q hp hq hd

theorem strict_rank_steps (M r steps : Nat) (h:r+steps≤M) : steps≤M := by omega

#print axioms saturated_contains
#print axioms saturated_no_refutation
#print axioms combine_derived
#print axioms strict_rank_steps
end ATG.Saturation2846
