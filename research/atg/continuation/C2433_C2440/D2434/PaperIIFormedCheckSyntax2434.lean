import PaperIITupleCert2434
import PaperIIConventionalSDWords
import BinaryPVSharpSearch1071

namespace ATG.PaperII.FormedCheckSyntax2434
open ATG.C2430 ATG.PaperII.TupleCert2434 ATG.PaperII.FormedBound2434
open ATG.PaperII.ConventionalSDWords
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVOpenInduction
open ATG.BinaryPVSharpSearch1071 ATG.BinaryPVCNCompiler
open PaperI.Native PNP.Strings PNP.Complexity
noncomputable section

theorem parsed_bits (w a b : Word) (h : parseSD w=some (a,b)) :
    bits false 0 w=a ∧ bits true 0 w=b := by
  rw [parse_sound w a b h]
  simp [encode_bits]

def certOpen {n : Nat} {P : Args n→Prop} (C : Cert P) : OpenFormula (n+1) :=
  .and (.le (.var 0) (weaken C.bound)) C.test

theorem certOpen_exact {n : Nat} {P : Args n→Prop} (C : Cert P) (w cert : Word) :
    standardEval (push (decodeBits cert) (tupleDecode n w)) (certOpen C) ↔ certRel C w cert := by
  have hv:=value_weaken standardStructure C.bound (tupleDecode n w) (decodeBits cert)
  simp only [standard_value] at hv
  change evalTerm (weaken C.bound) (push (decodeBits cert) (tupleDecode n w))=
    evalTerm C.bound (tupleDecode n w) at hv
  change (decodeBits cert≤evalTerm (weaken C.bound) (push (decodeBits cert) (tupleDecode n w)) ∧
    standardEval (push (decodeBits cert) (tupleDecode n w)) C.test)↔_
  rw [hv]
  rfl

theorem testOpen_bits_iff {n : Nat} (p : OpenFormula n) (x : Args n) :
    (evalTerm (testOpen p) x).bits=[true]↔standardEval x p := by
  rw [testOpen_exact]
  constructor
  · intro h
    have e:=congrArg decodeBits h
    rw [decode_bits] at e
    exact (boolNum_true _).mp (by simpa [decodeBits] using e)
  · intro h
    rw [(boolNum_true _).mpr h]
    exact Nat.one_bits

#print axioms parsed_bits
#print axioms certOpen_exact
#print axioms testOpen_bits_iff
end
end ATG.PaperII.FormedCheckSyntax2434
