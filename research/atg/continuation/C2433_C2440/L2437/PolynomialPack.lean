import StrictWidth
import PaperIIConePack
import PNP.Complexity.Polynomial

/-! Connect the syntax-derived bound to a literal polynomial over the
length of the actual historical packed parameter word. -/
namespace ATG.PaperII.PolynomialPack2437
open ATG.PaperII.StrictWidth2429
open ATG.PaperII
open ATG.BinaryPVFormation
open PNP.Complexity
noncomputable section

def polynomial : PolyExpr → Polynomial
  | .constant a => [a]
  | .input => [0,1]
  | .add a b => Polynomial.add (polynomial a) (polynomial b)
  | .mul a b => Polynomial.mul (polynomial a) (polynomial b)

theorem polynomial_exact (p : PolyExpr) (n : Nat) :
    Polynomial.eval (polynomial p) n = p.eval n := by
  induction p with
  | constant c => simp [polynomial,Polynomial.eval,PolyExpr.eval]
  | input => simp [polynomial,Polynomial.eval,PolyExpr.eval]
  | add a b ha hb => simp [polynomial,Polynomial.eval_add,PolyExpr.eval,ha,hb]
  | mul a b ha hb => simp [polynomial,Polynomial.eval_mul,PolyExpr.eval,ha,hb]

def packed {n : Nat} (x : Args n) : Word :=
  ConePack.encode (List.ofFn (fun j => (x j).bits))

theorem field_le_pack {ws : List Word} {w : Word} (h : w ∈ ws) :
    w.length ≤ (ConePack.encode ws).length := by
  induction ws with
  | nil => simp at h
  | cons a as ih =>
    rw [ConePack.encode_cons_length]
    rcases List.mem_cons.mp h with rfl|h'
    · omega
    · have hh := ih h'
      omega

theorem packed_input_width {n : Nat} (x : Args n) (j : Fin n) :
    (x j).bits.length ≤ (packed x).length := by
  exact field_le_pack (List.mem_ofFn.mpr ⟨j,rfl⟩)

/-- Uniform ordinary PNP polynomial in actual encoded input length.
It does not depend on the input values. -/
theorem packed_bound_width {n : Nat} (t : Term n) :
    ∃ p : Polynomial, ∀ x : Args n,
      (evalTerm t x).bits.length ≤ Polynomial.eval p (packed x).length := by
  obtain ⟨q,hq⟩ := strict_polynomial_width t
  refine ⟨polynomial q,?_⟩
  intro x
  rw [polynomial_exact]
  exact hq _ x (packed_input_width x)

#print axioms polynomial_exact
#print axioms field_le_pack
#print axioms packed_input_width
#print axioms packed_bound_width
end
end ATG.PaperII.PolynomialPack2437
