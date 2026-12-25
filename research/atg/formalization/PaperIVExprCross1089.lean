import PaperIVExprForest1089

/-! Arbitrary-arity typed circuit composition. Each input of the newer
layer is replaced by an actual earlier output wire, and each strictly
prior internal gate is shifted by the old block length. -/
namespace ATG.PaperIVExprProgram1089
open ATG.PaperIVVerifier1088 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080

def crossRewire {n m k l:Nat} (arg:Fin m→Output n k) (j:Fin l) :
    Fin m⊕Fin j.val→Fin n⊕Fin (k+j.val)
  | .inl a=>match arg a with
    | .inl b=>.inl b
    | .inr b=>.inr ⟨b.val,by omega⟩
  | .inr b=>.inr ⟨k+b.val,by omega⟩

def crossAppend {n m k l:Nat} (G:Program n k) (H:Program m l) (arg:Fin m→Output n k) : Program n (k+l) :=
  fun i=>Fin.addCases (motive:=fun i=>Op (Fin n⊕Fin i.val)) (fun j=>G j)
    (fun j=>mapOp (crossRewire arg j) (H j)) i

def crossOutput {n m k l:Nat} (arg:Fin m→Output n k) : Output m l→Output n (k+l)
  | .inl i=>oldOutput l (arg i)
  | .inr j=>.inr (Fin.natAdd k j)

theorem cross_old_gate {n m k l:Nat} (G:Program n k) (H:Program m l) (arg:Fin m→Output n k)
    (a:Fin n→Bool) (i:Fin k) :
    evalGate (crossAppend G H arg) true a (Fin.castAdd l i)=evalGate G true a i := by
  apply (Nat.strongRecOn (motive:=fun j:Nat=>∀ i:Fin k,i.val=j→
    evalGate (crossAppend G H arg) true a (Fin.castAdd l i)=evalGate G true a i) i.val) _ i rfl
  intro j ih i hi
  rw [evalGate_exact,evalGate_exact,crossAppend,Fin.addCases_left]
  congr 1
  funext f
  cases f with
  | inl f=>rfl
  | inr f=>
    change evalGate (crossAppend G H arg) true a
      (Fin.castAdd l (⟨f.val,f.isLt.trans i.isLt⟩:Fin k))=evalGate G true a ⟨f.val,f.isLt.trans i.isLt⟩
    exact ih f.val (hi ▸ f.isLt) _ rfl

theorem cross_old_output {n m k l:Nat} (G:Program n k) (H:Program m l) (arg:Fin m→Output n k)
    (a:Fin n→Bool) (o:Output n k) :
    outValue (crossAppend G H arg) a (oldOutput l o)=outValue G a o := by
  cases o with
  | inl i=>rfl
  | inr i=>exact cross_old_gate G H arg a i

theorem cross_new_gate {n m k l:Nat} (G:Program n k) (H:Program m l) (arg:Fin m→Output n k)
    (a:Fin n→Bool) (i:Fin l) :
    evalGate (crossAppend G H arg) true a (Fin.natAdd k i)=
      evalGate H true (fun j=>outValue G a (arg j)) i := by
  apply (Nat.strongRecOn (motive:=fun p:Nat=>∀ i:Fin l,i.val=p→
    evalGate (crossAppend G H arg) true a (Fin.natAdd k i)=
      evalGate H true (fun j=>outValue G a (arg j)) i) i.val) _ i rfl
  intro p ih j hj
  rw [evalGate_exact,evalGate_exact,crossAppend,Fin.addCases_right,mapOp_eval]
  congr 1
  funext z
  cases z with
  | inl z=>
    have he:=cross_old_output G H arg a (arg z)
    cases h:arg z with
    | inl u=>simpa [crossRewire,operand,Function.comp_def,valuation,input,outputWire,oldOutput,h,outValue] using he
    | inr u=>simpa [crossRewire,operand,Function.comp_def,valuation,wire,input,outputWire,oldOutput,h,outValue] using he
  | inr z=>
    change evalGate (crossAppend G H arg) true a (Fin.natAdd k (⟨z.val,z.isLt.trans j.isLt⟩:Fin l))=
      evalGate H true (fun a'=>outValue G a (arg a')) ⟨z.val,z.isLt.trans j.isLt⟩
    exact ih z.val (hj ▸ z.isLt) _ rfl

theorem cross_new_output {n m k l:Nat} (G:Program n k) (H:Program m l) (arg:Fin m→Output n k)
    (a:Fin n→Bool) (o:Output m l) :
    outValue (crossAppend G H arg) a (crossOutput arg o)=outValue H (fun j=>outValue G a (arg j)) o := by
  cases o with
  | inl i=>exact cross_old_output G H arg a (arg i)
  | inr i=>exact cross_new_gate G H arg a i

def compose {n m p:Nat} (A:Family n m) (B:Family m p):Family n p :=
  ⟨A.gates+B.gates,crossAppend A.G B.G A.out,fun i=>crossOutput A.out (B.out i)⟩

theorem compose_exact {n m p:Nat} (A:Family n m) (B:Family m p) (a:Fin n→Bool) (i:Fin p) :
    outValue (compose A B).G a ((compose A B).out i)=
      outValue B.G (fun j=>outValue A.G a (A.out j)) (B.out i) :=
  cross_new_output A.G B.G A.out a (B.out i)

end ATG.PaperIVExprProgram1089
