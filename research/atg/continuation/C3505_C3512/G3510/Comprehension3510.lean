import Quantifier3510
import BinaryPVComprehensionExact

namespace G3510
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBoundedInduction ATG.BinaryPVBaseAxioms ATG.BinaryPVProof
open ATG.BinaryPVSharpSearch1071 ATG.BinaryPVComprehension ATG.BinaryPVComprehensionExact
open ATG.BinaryPVGrammarBits ATG.BinaryPVCNCompiler
open ATG.BinaryPVCut ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 3000000

def collect {n:Nat}(p:Sharp (n+1))(c:Term n):Term n:=
  .app (packedCode (.compose (sharpTest p))) (Fin.cases c Term.var)
def bitTest {n:Nat}(w i:Term n):OpenFormula n:=.eq (.app bitCode ![w,i]) one

theorem collect_exact {n:Nat}(p:Sharp (n+1))(c:Term n)(x:Args n):
    evalTerm (collect p c) x=evalCode (packedCode (.compose (sharpTest p))) (push (evalTerm c x) x):=by
  change evalCode (packedCode (.compose (sharpTest p))) (fun j=>evalTerm (Fin.cases c Term.var j) x)=_
  congr 1;funext j;cases j using Fin.cases <;>rfl

theorem collect_bound_standard {n:Nat}(p:Sharp (n+1))(c:Term n)(x:Args n):
    (evalTerm (collect p c) x).size≤(evalTerm c x).size:=by
  rw [collect_exact]
  have hp (j:Nat):evalCode (.compose (sharpTest p)) (push j x)≤1:=by
    change evalTerm (sharpTest p) (push j x)≤1
    rw [sharpTest_exact];exact boolNum_le _
  rw [packed_exact _ _ hp]
  exact Nat.size_le.mpr (packed_lt _ _ hp _)

theorem collect_bit_standard {n:Nat}(p:Sharp (n+1))(c:Term n)(x:Args n)(j:Nat):
    rawBit j (evalTerm (collect p c) x).bits↔
      j<(evalTerm c x).size∧standardEval (push j x) (OTest p):=by
  rw [collect_exact]
  have hp (r:Nat):evalCode (.compose (sharpTest p)) (push r x)≤1:=by
    change evalTerm (sharpTest p) (push r x)≤1
    rw [sharpTest_exact];exact boolNum_le _
  rw [packed_bit_exact _ _ hp]
  rfl

def idxLT {n:Nat}(c:Term n):OpenFormula (n+1):=
  .and (.le (.var 0) (weaken (len c))) (.not (.eq (.var 0) (weaken (len c))))

def collectBitLaw {n:Nat}(p:Sharp (n+1))(c:Term n):OpenFormula (n+1):=
  iffF (bitTest (weaken (collect p c)) (.var 0)) (.and (idxLT c) (OTest p))

theorem collect_bit_law_standard {n:Nat}(p:Sharp (n+1))(c:Term n)(X:Args (n+1)):
    standardEval X (collectBitLaw p c):=by
  let x:Args n:=fun j=>X j.succ
  let j:=X 0
  have he:extend j x=X:=by funext i;cases i using Fin.cases <;>rfl
  rw [←he,←standard_open]
  have hL:value standardStructure (.app bitCode ![weaken (collect p c),.var 0]) (extend j x)=
      evalCode bitCode ![evalTerm (collect p c) x,j]:=by
    change standardStructure.func bitCode
      (fun i=>value standardStructure (![weaken (collect p c),.var 0] i) (extend j x))=_
    have he':(fun i=>value standardStructure (![weaken (collect p c),.var 0] i) (extend j x))=
      ![evalTerm (collect p c) x,j]:=by
      funext i;cases i using Fin.cases
      · exact (value_weaken standardStructure _ x j).trans (standard_value _ _)
      · rename_i i;rw [Fin.eq_zero i];rfl
    rw [he'];rfl
  have hb:value standardStructure (weaken (len c)) (extend j x)=(evalTerm c x).size:=by
    rw [value_weaken,standard_value];rfl
  change ((value standardStructure (.app bitCode ![weaken (collect p c),.var 0]) (extend j x)=(1:Nat))→
    ((j≤value standardStructure (weaken (len c)) (extend j x)∧j≠value standardStructure (weaken (len c)) (extend j x))∧
      TestTruth standardStructure (extend j x) p))∧
    (((j≤value standardStructure (weaken (len c)) (extend j x)∧j≠value standardStructure (weaken (len c)) (extend j x))∧
      TestTruth standardStructure (extend j x) p)→value standardStructure (.app bitCode ![weaken (collect p c),.var 0]) (extend j x)=(1:Nat))
  rw [hL,hb,raw_bit_bool,boolNum_true]
  have hs:TestTruth standardStructure (extend j x) p↔standardEval (push j x) (OTest p):=(standard_open _ _)
  rw [hs,collect_bit_standard,Nat.lt_iff_le_and_ne]
  exact ⟨id,id⟩

theorem collect_bound_model {M:Structure}(HU:UOpen M){n:Nat}(p:Sharp (n+1))(c:Term n)(x:Env M n):
    M.le (value M (len (collect p c)) x) (value M (len c) x):=by
  exact HU (.le (len (collect p c)) (len c)) (collect_bound_standard p c) x

theorem collect_bit_model {M:Structure}(HU:UOpen M){n:Nat}(p:Sharp (n+1))(c:Term n)(x:Env M n)(j:M.Carrier):
    Holds M (extend j x) (embedOpen (bitTest (weaken (collect p c)) (.var 0)))↔
      (M.le j (value M (len c) x)∧j≠value M (len c) x)∧
      Holds M (extend j x) (bEmbed (sharpB p)):=by
  have h:=HU (collectBitLaw p c) (collect_bit_law_standard p c) (extend j x)
  change (_→((M.le j (value M (weaken (len c)) (extend j x))∧
      j≠value M (weaken (len c)) (extend j x))∧TestTruth M (extend j x) p))∧
    (((M.le j (value M (weaken (len c)) (extend j x))∧
      j≠value M (weaken (len c)) (extend j x))∧TestTruth M (extend j x) p)→_) at h
  rw [value_weaken,sharp_test_model HU] at h
  exact ⟨h.1,h.2⟩

#print axioms collect_exact
#print axioms collect_bound_standard
#print axioms collect_bit_standard
#print axioms collect_bit_law_standard
#print axioms collect_bound_model
#print axioms collect_bit_model
end
end G3510
