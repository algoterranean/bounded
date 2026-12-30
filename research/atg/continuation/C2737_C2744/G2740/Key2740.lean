import LiveScan2724
import BinaryPVFOL
import Mathlib.Tactic.FinCases
namespace ATG.G2740
open ATG.G2724 ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration ATG.BinaryPVFOL
noncomputable section

-- n full input clock, g full gate clock, t paid key clock, c teacher code.
-- A block of one row returns exactly its second-parent low bit. Key emitted
-- high-to-low, so row i stores key bit |t|-1-i.
def width : Term 4 := len (add (len (.var 0)) (len (.var 1)))
def keyTerm : Term 4 := .app liveCode ![.var 2,.var 3,width,one]
def keyCode : Code 4 := .compose keyTerm

theorem key_exact (n g t c:Nat):evalCode keyCode ![n,g,t,c]=evalCode liveCode ![t,c,(n.size+g.size).size,1] := by
  change evalCode liveCode (fun i=>evalTerm (![.var 2,.var 3,width,one] i) ![n,g,t,c])=_
  congr 1;funext i;fin_cases i <;> rfl

theorem bit_exact (n g t c j:Nat)(hj:j<t.size):
    evalCode keyCode ![n,g,t,c]/2^(t.size-1-j)%2=1 ↔ tag c (n.size+g.size).size j=1 := by
  rw [key_exact,actual_read _ _ _ _ _ hj]
  simp only [Nat.mul_one]
  constructor
  · rintro ⟨i,hi,hl,hr,ht⟩
    have h:i=j:=by omega
    subst i;exact ht
  · intro h;exact ⟨j,hj,by omega,by omega,h⟩

theorem key_bound (n g t c:Nat):evalCode keyCode ![n,g,t,c]<2^t.size:=by
  rw [key_exact,live_exact];exact table_bound _ _ _ _ _

-- Any one fixed actual formed FP consumer (PRF-table generation is such an
-- ordinary FP function in the paid n and key) can consume extracted key.
def sourceTerm (emit:Code 2):Term 4 := .app emit ![.var 0,keyTerm]
def sourceCode (emit:Code 2):Code 4 := .compose (sourceTerm emit)

theorem source_exact (emit:Code 2)(n g t c:Nat):evalCode (sourceCode emit) ![n,g,t,c]=
    evalCode emit ![n,evalCode keyCode ![n,g,t,c]] := by
  change evalCode emit (fun i=>evalTerm (![.var 0,keyTerm] i) ![n,g,t,c])=_
  congr 1;funext i;fin_cases i <;> rfl

def clockPow : Nat→Term 2
  | 0=>one
  | d+1=>.app clockMul ![clockPow d,.var 0]

theorem clockPow_exact (d n c:Nat):(evalTerm (clockPow d) ![n,c]).size=n.size^d := by
  induction d with
  | zero=>change (1:Nat).size=n.size^0; simp
  | succ d ih=>
    change (evalCode clockMul ![evalTerm (clockPow d) ![n,c],n]).size=_
    rw [clockMul_exact,ih,pow_succ]

def source2 (a k:Nat)(emit:Code 2):Code 2 := .compose
  (.app (sourceCode emit) ![.var 0,clockPow k,clockPow a,.var 1])

theorem source2_exact (a k:Nat)(emit:Code 2)(n c:Nat):evalCode (source2 a k emit) ![n,c]=
    evalCode emit ![n,evalCode keyCode ![n,evalTerm (clockPow k) ![n,c],evalTerm (clockPow a) ![n,c],c]] := by
  change evalCode (sourceCode emit) (fun i=>evalTerm (![.var 0,clockPow k,clockPow a,.var 1] i) ![n,c])=_
  have hv:(fun i=>evalTerm (![.var 0,clockPow k,clockPow a,.var 1] i) ![n,c])=
    ![n,evalTerm (clockPow k) ![n,c],evalTerm (clockPow a) ![n,c],c]:=by
      funext i;fin_cases i <;> rfl
  rw [hv,source_exact]

#print axioms clockPow_exact
#print axioms source2_exact
#print axioms key_exact
#print axioms bit_exact
#print axioms key_bound
#print axioms source_exact
end
end ATG.G2740
