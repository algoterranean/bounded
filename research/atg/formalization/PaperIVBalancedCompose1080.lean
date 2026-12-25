import PaperIVBalancedCircuit1079

/-! Actual topological circuit concatenation and input substitution. No
semantic composition certificate is supplied: the resulting program is
a typed executable gate array, and its evaluator has the exact composed
semantics for every chart/input assignment. -/
namespace ATG.PaperIVBalanced1080
open PaperIVBalanced1079 SparsePLSPoint

abbrev Output (n k : Nat) := Fin n ⊕ Fin k

def outputWire {n k : Nat} : Output n k→Wire n k
  | .inl i=>input i
  | .inr j=>wire j

def mapOp {α β : Type*} (f : α→β) : Op α→Op β
  | .zero=>.zero
  | .one=>.one
  | .copy a=>.copy (f a)
  | .neg a=>.neg (f a)
  | .xor a b=>.xor (f a) (f b)
  | .and a b=>.and (f a) (f b)

theorem mapOp_eval {α β : Type*} (f : α→β) (x : β→Bool) (t : Bool) (g : Op α) :
    (mapOp f g).eval t x=g.eval t (x∘f) := by cases g <;> rfl

def rewire {n k l : Nat} (arg : Fin n→Output n k) (j : Fin l) :
    Fin n ⊕ Fin j.val→Fin n ⊕ Fin (k+j.val)
  | .inl a=>match arg a with
    | .inl b=>.inl b
    | .inr b=>.inr ⟨b.val,by omega⟩
  | .inr b=>.inr ⟨k+b.val,by omega⟩

def appendProgram {n k l : Nat} (G : Program n k) (H : Program n l)
    (arg : Fin n→Output n k) : Program n (k+l) :=
  fun i=>Fin.addCases (motive:=fun i=>Op (Fin n ⊕ Fin i.val))
    (fun j=>G j) (fun j=>mapOp (rewire arg j) (H j)) i

def oldOutput {n k : Nat} (l : Nat) : Output n k→Output n (k+l)
  | .inl i=>.inl i
  | .inr i=>.inr (Fin.castAdd l i)

def newOutput {n k l : Nat} (arg : Fin n→Output n k) : Output n l→Output n (k+l)
  | .inl i=>oldOutput l (arg i)
  | .inr j=>.inr (Fin.natAdd k j)

theorem append_gate_old {n k l : Nat} (G : Program n k) (H : Program n l)
    (arg : Fin n→Output n k) (t : Bool) (a : Fin n→Bool) (i : Fin k) :
    evalGate (appendProgram G H arg) t a (Fin.castAdd l i)=evalGate G t a i := by
  apply (Nat.strongRecOn (motive:=fun x : Nat=>∀ i : Fin k,i.val=x→
    evalGate (appendProgram G H arg) t a (Fin.castAdd l i)=evalGate G t a i) i.val) _ i rfl
  intro p ih j hj
  rw [evalGate_exact,evalGate_exact,appendProgram,Fin.addCases_left]
  congr 1
  funext z
  cases z with
  | inl z=>rfl
  | inr z=>
    change evalGate (appendProgram G H arg) t a
      (Fin.castAdd l (⟨z.val,z.isLt.trans j.isLt⟩ : Fin k))=
        evalGate G t a ⟨z.val,z.isLt.trans j.isLt⟩
    exact ih z.val (hj ▸ z.isLt) _ rfl

theorem append_output_old {n k l : Nat} (G : Program n k) (H : Program n l)
    (arg : Fin n→Output n k) (t : Bool) (a : Fin n→Bool) (o : Output n k) :
    valuation (appendProgram G H arg) t a (outputWire (oldOutput l o))=
      valuation G t a (outputWire o) := by
  cases o with
  | inl i=>rfl
  | inr i=>exact append_gate_old G H arg t a i

theorem append_gate_new {n k l : Nat} (G : Program n k) (H : Program n l)
    (arg : Fin n→Output n k) (t : Bool) (a : Fin n→Bool) (i : Fin l) :
    evalGate (appendProgram G H arg) t a (Fin.natAdd k i)=
      evalGate H t (fun j=>valuation G t a (outputWire (arg j))) i := by
  apply (Nat.strongRecOn (motive:=fun x : Nat=>∀ i : Fin l,i.val=x→
    evalGate (appendProgram G H arg) t a (Fin.natAdd k i)=
      evalGate H t (fun j=>valuation G t a (outputWire (arg j))) i) i.val) _ i rfl
  intro p ih j hj
  rw [evalGate_exact,evalGate_exact,appendProgram,Fin.addCases_right,mapOp_eval]
  congr 1
  funext z
  cases z with
  | inl z=>
    have he:=append_output_old G H arg t a (arg z)
    cases h : arg z with
    | inl u=>simpa [rewire,operand,Function.comp_def,valuation,input,outputWire,oldOutput,h] using he
    | inr u=>simpa [rewire,operand,Function.comp_def,valuation,wire,input,outputWire,oldOutput,h] using he
  | inr z=>
    change evalGate (appendProgram G H arg) t a
      (Fin.natAdd k (⟨z.val,z.isLt.trans j.isLt⟩ : Fin l))=
        evalGate H t (fun j=>valuation G t a (outputWire (arg j))) ⟨z.val,z.isLt.trans j.isLt⟩
    exact ih z.val (hj ▸ z.isLt) _ rfl

theorem append_output_new {n k l : Nat} (G : Program n k) (H : Program n l)
    (arg : Fin n→Output n k) (t : Bool) (a : Fin n→Bool) (o : Output n l) :
    valuation (appendProgram G H arg) t a (outputWire (newOutput arg o))=
      valuation H t (fun j=>valuation G t a (outputWire (arg j))) (outputWire o) := by
  cases o with
  | inl i=>exact append_output_old G H arg t a (arg i)
  | inr i=>exact append_gate_new G H arg t a i

end ATG.PaperIVBalanced1080
