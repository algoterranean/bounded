import PlusProofFormula2709
import GenTransform2709
namespace ATG.PAResearch.L2709
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2653 ATG.PAResearch.L2701
open Arithmetic (feval)

def proofEnv (p c:Nat):Nat→Nat:=fun i=>if i=0 then p else c

-- Transforms standard proof numerals in *any* PA model, via the exact
-- original checker representation. This is not arbitrary-internal
-- modus ponens from nonstandard existential proof witnesses.
theorem numeral_MP (A:Arithmetic.{0}) (P:ModelsPA A) (p q:Nat) (f g:DFormula)
    (hp:feval A (standardEnv A (proofEnv p (gnumDF (.imp f g)))) PlusAccept)
    (hq:feval A (standardEnv A (proofEnv q (gnumDF f))) PlusAccept):
    feval A (standardEnv A (proofEnv (mergeCodes p q) (gnumDF g))) PlusAccept:=by
  rw [PlusAccept_numerals A P] at hp hq ⊢
  simp [proofEnv] at hp hq ⊢
  exact mergeCodes_correct hp hq

theorem numeral_Gen (A:Arithmetic.{0}) (P:ModelsPA A) (p:Nat) (f:DFormula)
    (hp:feval A (standardEnv A (proofEnv p (gnumDF f))) PlusAccept):
    feval A (standardEnv A (proofEnv (generalizeCode p) (gnumDF (.all f)))) PlusAccept:=by
  rw [PlusAccept_numerals A P] at hp ⊢
  simp [proofEnv] at hp ⊢
  exact generalizeCode_correct hp

#print axioms numeral_MP
#print axioms numeral_Gen
end ATG.PAResearch.L2709
