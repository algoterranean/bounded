import NativeVerifier2430
import PNP.Complexity.ForwardNP.Foundations
namespace ATG.C2430
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
open PNP.Complexity PNP.Strings PNP.Problems

/-- An explicit ordinary self-delimiting tuple encoding. -/
def tupleEncode : {n:Nat}→Args n→BitString
  | 0,_ => []
  | n+1,x => encodeSD (x 0).bits (tupleEncode (tail x))

/-- A total decoder deliberately maps malformed strings to zero data.
    This makes the language complement a literal complement. -/
def tupleDecode : (n:Nat)→BitString→Args n
  | 0,_ => Fin.elim0
  | n+1,w =>
    match parseSD w with
    | some (a,b)=>push (decodeBits a) (tupleDecode n b)
    | none=>fun _=>0

theorem tuple_roundtrip : {n:Nat}→(x:Args n)→tupleDecode n (tupleEncode x)=x
  | 0,x=> by funext j; exact Fin.elim0 j
  | n+1,x=>by
    rw [tupleEncode,tupleDecode,decode_encodeSD]
    change push (decodeBits (x 0).bits) (tupleDecode n (tupleEncode (tail x)))=x
    rw [decode_bits,tuple_roundtrip (tail x)]
    funext j; cases j using Fin.cases <;>rfl

def tupleLang {n:Nat}(P:Args n→Prop):Language :=
  fun w=>P (tupleDecode n w)

theorem tupleLang_exact {n:Nat}(P:Args n→Prop)(x:Args n):
    tupleLang P (tupleEncode x) ↔ P x := by rw [tupleLang,tuple_roundtrip]

def TupleNP {n:Nat}(P:Args n→Prop):Prop := inNP_verifier_sd (tupleLang P)

/-- NP=coNP in the archived, ordinary polynomial-time TM verifier
    formulation (the input/certificate separator is part of the code). -/
def ActualNPCoNP : Prop :=
  ∀ L:Language, inNP_verifier_sd L → inNP_verifier_sd (compl L)

/-- Missing compiler contract, restricted to actual self-delimiting tuple
    predicates. Neither direction assumes BForm truth or bounded elementarity. -/
structure TupleVerifierCompiler : Prop where
  sound : ∀ {n:Nat}(P:Args n→Prop), FormedNP P→TupleNP P
  complete : ∀ {n:Nat}(P:Args n→Prop), TupleNP P→FormedNP P

theorem formed_complement_of_actual (h:ActualNPCoNP)(C:TupleVerifierCompiler) :
    FormedComplement := by
  intro n P hP
  apply C.complete
  exact h (tupleLang P) (C.sound P hP)

theorem actual_bounded_truth (h:ActualNPCoNP)(C:TupleVerifierCompiler)
    {n:Nat}(p:BForm n): FormedNP (StdTruth p) :=
  fixed_bounded_truth_NP (formed_complement_of_actual h C) p

#print axioms tuple_roundtrip
#print axioms formed_complement_of_actual
#print axioms actual_bounded_truth
end ATG.C2430
