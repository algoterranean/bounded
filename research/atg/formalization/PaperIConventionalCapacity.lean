import PNP.Complexity.VerifierToNP
import PNP.Intuitionistic.MachineComplexity

/-! Obtain actual polynomial clock capacity from the original proved
repository single-tape measure machine, including the positive input
right-sentinel column. No evaluation-time or padding premise is added. -/
namespace PaperI.ConventionalInit
open PNP.Strings PNP.TM PNP.Complexity PNP.TM.Tape
open PNP.Intuitionistic.SATArithmetic.MachineComplexity

def budgetPoly (d:Nat) : Polynomial := Polynomial.add (clockPolynomial d) [1]

theorem budgetPoly_exact (d n:Nat) : (budgetPoly d).eval n=(n+2)^d+1 := by
  rw [budgetPoly,Polynomial.eval_add,clockPolynomial_eval]
  rfl

theorem actual_capacity_machine (d:Nat) :
    ∃ n,∃ M:TM n,∃ p:Polynomial,∀ F:BitString,∃ tape,
      RunBounded M (initTape F) tape (p.eval F.length) ∧
      TapeEquiv tape (budgetTapeFor ((F.length+2)^d+1) F) := by
  obtain ⟨n,M,p,h⟩:=measureMachine_polyBounded (budgetPoly d)
  refine ⟨n,M,p,?_⟩
  intro F
  simpa only [budgetPoly_exact] using h F

theorem allocated_width_covers (d n t:Nat) (ht:t≤(n+2)^d) :
    t≤n+((n+2)^d+1) ∧ n+1≤n+((n+2)^d+1) := by
  omega

#print axioms budgetPoly_exact
#print axioms actual_capacity_machine
#print axioms allocated_width_covers
end PaperI.ConventionalInit
