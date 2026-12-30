
namespace ATG.PAResearch.L2645
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2581 ATG.PAResearch.L2589 ATG.PAResearch.L2621 ATG.PAResearch.L2637Core ATG.PAResearch.L2637
open Arithmetic (feval teval)

theorem numeral_standard (ρ:Nat→Nat) (n:Nat):teval StandardNat ρ (numeral n)=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ ih

theorem denseGraph_standard (a b B K:Nat):
    feval StandardNat (graphEnv StandardNat B K) (denseGraph a b) ↔ B=2^(2^(a*K+b)+1) := by
  rw [denseGraph_eval StandardNat StandardNat_PA]
  simp only [numeral_standard,power_standard]
  change (∃n:Nat,n=2^(a*K+b)∧B=2^(n+1))↔_
  constructor
  · rintro ⟨n,rfl,h⟩;exact h
  · intro h;exact ⟨_,rfl,h⟩

-- Actual literal bounded witness matrix, with substitutions normalized away.
noncomputable def denseGraphLiteral (a b:Nat):LiteralBounded (denseGraphSigma a b).matrix :=
  normalizeBounded (denseGraphSigma a b).bounded

theorem denseGraph_literal_exact (a b:Nat) (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env):
    feval A ρ (denseGraph a b)↔∃w,feval A (Arithmetic.push w ρ) (denseGraphSigma a b).matrix :=
  (denseGraphSigma a b).exact A P ρ

#print axioms ATG.PAResearch.L2589.StandardNat_PA
#print axioms ATG.PAResearch.L2637.power_standard
#print axioms denseGraph_standard
#print axioms denseGraphLiteral
#print axioms denseGraph_literal_exact
end ATG.PAResearch.L2645
