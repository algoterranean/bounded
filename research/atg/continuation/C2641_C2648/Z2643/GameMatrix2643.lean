import BinaryPVBaseAxioms
import Mathlib.Tactic.FinCases

namespace GameMatrix2643
open ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms ATG.BinaryPVCut
noncomputable section

/-- Actual open matrix of Oliveira's original EF lower-bound sentence,
with free context [anchor, formula, assignment, proof].
Sat and Proof are the chosen actual original arity-two verifier codes. -/
def matrix (sat proof : Code 2) : OpenFormula 4 :=
  .and (.le (.var 0) (.var 1))
    (.and
      (.imp (.le (.var 2) (.var 1)) (.eq (.app sat ![.var 1,.var 2]) one))
      (.imp (.le (len (.var 3)) (sh (len (.var 1)) (len (.var 1))))
        (.not (.eq (.app proof ![.var 1,.var 3]) one))))

theorem matrix_std (sat proof : Code 2) (a f y p : Nat) :
    standardEval ![a,f,y,p] (matrix sat proof) ↔
      a≤f ∧ (y≤f → evalCode sat ![f,y]=1) ∧
      (p.size≤smash f.size f.size → evalCode proof ![f,p]≠1) := by
  have hs : (fun j : Fin 2 => evalTerm ((![.var 1,.var 2] : Fin 2 → Term 4) j) ![a,f,y,p]) = ![f,y] := by
    funext j
    fin_cases j <;> rfl
  have hp : (fun j : Fin 2 => evalTerm ((![.var 1,.var 3] : Fin 2 → Term 4) j) ![a,f,y,p]) = ![f,p] := by
    funext j
    fin_cases j <;> rfl
  unfold matrix
  simp only [standardEval,evalTerm,sh,len,one,succ,z,evalCode]
  rw [hs,hp]
  rfl

theorem small_response (sat proof : Code 2) (a f : Nat) (h : f<a) :
    ¬ standardEval ![a,f,0,0] (matrix sat proof) := by
  rw [matrix_std]
  exact fun h'=>Nat.not_le_of_lt h h'.1

theorem falsifier_response (sat proof : Code 2) (a f y : Nat)
    (hy : y≤f) (hf : evalCode sat ![f,y]≠1) :
    ¬ standardEval ![a,f,y,0] (matrix sat proof) := by
  rw [matrix_std]
  exact fun h=>hf (h.2.1 hy)

theorem proof_response (sat proof : Code 2) (a f p : Nat)
    (cap : p.size≤smash f.size f.size) (hp : evalCode proof ![f,p]=1) :
    ¬ standardEval ![a,f,0,p] (matrix sat proof) := by
  rw [matrix_std]
  exact fun h=>h.2.2 cap hp

/-- Literal teacher proof-cap inequality: any power exponent ≤ numerical
bitlength of physical formula length stays inside the ORIGINAL smash cap. -/
theorem polynomial_cap_le_Q (L c : Nat) (hc : c≤L.size) : L^c≤smash L L := by
  unfold smash
  calc
    L^c ≤ (2^L.size)^c := Nat.pow_le_pow_left (Nat.lt_size_self L).le _
    _ = 2^(L.size*c) := (Nat.pow_mul ..).symm
    _ ≤ 2^(L.size*L.size) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)

theorem bounded_proof_response (sat proof : Code 2) (a f p c : Nat)
    (hc : c≤f.size.size) (hbound : p.size≤f.size^c)
    (hp : evalCode proof ![f,p]=1) :
    ¬ standardEval ![a,f,0,p] (matrix sat proof) :=
  proof_response sat proof a f p
    (hbound.trans (polynomial_cap_le_Q f.size c hc)) hp

#print axioms matrix_std
#print axioms small_response
#print axioms falsifier_response
#print axioms proof_response
#print axioms polynomial_cap_le_Q
#print axioms bounded_proof_response
end
end GameMatrix2643
