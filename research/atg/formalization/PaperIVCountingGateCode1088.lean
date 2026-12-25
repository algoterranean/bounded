import PaperIVCountingEquiv1088
namespace ATG.PaperIVCounting1088
open ATG.PaperIVBalanced1079

def operandCode {n i : Nat} : Fin n⊕Fin i → Nat
  | .inl j => j.val
  | .inr j => n+j.val

theorem operandCode_bound {n i : Nat} (a : Fin n⊕Fin i) : operandCode a<n+i := by
  cases a <;> simp [operandCode] <;> omega

def decodeOperand (n i x : Nat) : Option (Fin n⊕Fin i) :=
  if h:x<n then some (.inl ⟨x,h⟩)
  else if h:x<n+i then some (.inr ⟨x-n,by omega⟩) else none

theorem decodeOperand_roundtrip {n i : Nat} (a : Fin n⊕Fin i) :
    decodeOperand n i (operandCode a)=some a := by
  cases a with
  | inl j => simp [decodeOperand,operandCode,j.isLt]
  | inr j =>
    have h : ¬n+j.val<n := by omega
    have h' : n+j.val<n+i := by omega
    simp [decodeOperand,operandCode,h,h']

structure GateCode where
  tag : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def encodeGate {n i : Nat} : Op (Fin n⊕Fin i) → GateCode
  | .zero => ⟨0,0,0⟩
  | .one => ⟨1,0,0⟩
  | .copy a => ⟨2,operandCode a,0⟩
  | .neg a => ⟨3,operandCode a,0⟩
  | .xor a b => ⟨4,operandCode a,operandCode b⟩
  | .and a b => ⟨5,operandCode a,operandCode b⟩

def decodeGate (n i : Nat) (g : GateCode) : Option (Op (Fin n⊕Fin i)) :=
  match g.tag with
  | 0 => if g.a=0 ∧ g.b=0 then some .zero else none
  | 1 => if g.a=0 ∧ g.b=0 then some .one else none
  | 2 => if g.b=0 then (decodeOperand n i g.a).map .copy else none
  | 3 => if g.b=0 then (decodeOperand n i g.a).map .neg else none
  | 4 => do
    let a ← decodeOperand n i g.a
    let b ← decodeOperand n i g.b
    pure (.xor a b)
  | 5 => do
    let a ← decodeOperand n i g.a
    let b ← decodeOperand n i g.b
    pure (.and a b)
  | _ => none

theorem decodeGate_roundtrip {n i : Nat} (g : Op (Fin n⊕Fin i)) :
    decodeGate n i (encodeGate g)=some g := by
  cases g <;> simp [decodeGate,encodeGate,decodeOperand_roundtrip]

def codeField (g : GateCode) (j : Fin 3) : Nat :=
  triple g.tag g.a g.b j

theorem gateFields_bound {n i : Nat} (g : Op (Fin n⊕Fin i)) (j : Fin 3) :
    codeField (encodeGate g) j < n+i+6 := by
  have h (a : Fin n⊕Fin i) := operandCode_bound a
  fin_cases j <;> cases g <;> simp [encodeGate,codeField,triple] <;> try omega
  all_goals exact (h _).trans (by omega)

theorem codeField_reconstruct (g : GateCode) :
    GateCode.mk (codeField g 0) (codeField g 1) (codeField g 2)=g := by
  cases g
  rfl

#print axioms operandCode_bound
#print axioms decodeOperand_roundtrip
#print axioms decodeGate_roundtrip
#print axioms gateFields_bound
#print axioms codeField_reconstruct
end ATG.PaperIVCounting1088
