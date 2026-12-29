import HistoricalCookCNF
import PaperIIPCMPermitTableAlgebra
import PaperIIPCMParamTable
import PaperIIPCMConditionalWord
import PaperIIPCMFlattenFull
import PaperIIPCMIdentity
import PaperIIPCMRecordLocal
import PaperIIPCMRecordCompose

/-! A physical historical CNF renderer using the old native table,
conditional, word concatenation, and literal pairing kernels. Unlike the
Paper IV compiler's measured pass output, this is a WRep construction.
Variable names remain unary strokes and no extra final marker is emitted:
the canonical SAT hull marks the raw output when invoking the verifier. -/
namespace ATG.PaperII.NativeHistoricalRenderer2437
open PaperI.Native PCMKernelClosure HistoricalCook2429
open PCMPermitTableAlgebra PCMRecordLocal
noncomputable section

theorem physicalTable : PTable := by
  intro f hf
  exact PCMParamTable.table f hf

def litPacket (n : Nat) (b : Bool) : Word :=
  pairRaw (List.replicate n true) [b]

def signQuery (w : Word) : Bool := right w == [true]
theorem signQuery_rep : BRep signQuery :=
  PCMBooleanComp.boolComp _ _ (eqConst_rep [true]) PCMRight.right_rep

def signWord (w : Word) : Word :=
  if signQuery w then tokenPos else tokenNeg
theorem signWord_rep : WRep signWord :=
  PCMConditionalWord.ifWord_rep _ _ _ signQuery_rep
    (ProducerBasic.const_rep _) (ProducerBasic.const_rep _)

def strokes (w : Word) : Word :=
  PCMFlattenFull.flatten (tableOf (fun _ => tokenStroke) left id w)
theorem strokes_rep : WRep strokes :=
  PCMWordCompFull.wordComp _ _ PCMFlattenFull.flatten_rep
    (tableOf_rep physicalTable _ _ _ (ProducerBasic.const_rep _) PCMLeft.left_rep PCMIdentity.identity_rep)

theorem strokes_exact (n : Nat) (b : Bool) :
    strokes (litPacket n b) = (List.replicate (n+1) tokenStroke).flatten := by
  rw [strokes,tableOf_exact,PCMFlattenFull.flatten_encoded]
  simp [litPacket,left_pair,List.map_const]

def literalWord (w : Word) : Word :=
  signWord w ++ strokes w ++ tokenEnd
theorem literalWord_rep : WRep literalWord :=
  ProducerClockFields.append_rep _ _
    (ProducerClockFields.append_rep _ _ signWord_rep strokes_rep) (ProducerBasic.const_rep _)

theorem literalWord_exact (n : Nat) (b : Bool) :
    literalWord (litPacket n b) = encodeLiteral ⟨n,b⟩ := by
  rw [literalWord,strokes_exact]
  cases b <;> simp [signWord,signQuery,litPacket,right_pair,encodeLiteral]

def clausePacket (a b c : Literal) : Word :=
  pairRaw (litPacket a.zeroBasedName a.positive)
    (pairRaw (litPacket b.zeroBasedName b.positive) (litPacket c.zeroBasedName c.positive))

def lit1 : Word → Word := fun w => literalWord (left w)
def lit2 : Word → Word := fun w => literalWord (left (right w))
def lit3 : Word → Word := fun w => literalWord (right (right w))

theorem lit1_rep : WRep lit1 :=
  PCMWordCompFull.wordComp _ _ literalWord_rep PCMLeft.left_rep
theorem lit2_rep : WRep lit2 :=
  PCMWordCompFull.wordComp _ _ literalWord_rep
    (PCMWordCompFull.wordComp _ _ PCMLeft.left_rep PCMRight.right_rep)
theorem lit3_rep : WRep lit3 :=
  PCMWordCompFull.wordComp _ _ literalWord_rep
    (PCMWordCompFull.wordComp _ _ PCMRight.right_rep PCMRight.right_rep)

def clauseWord (w : Word) : Word := tokenOpen ++ lit1 w ++ lit2 w ++ lit3 w ++ tokenClose
theorem clauseWord_rep : WRep clauseWord :=
  ProducerClockFields.append_rep _ _
    (ProducerClockFields.append_rep _ _
      (ProducerClockFields.append_rep _ _
        (ProducerClockFields.append_rep _ _ (ProducerBasic.const_rep _) lit1_rep) lit2_rep)
      lit3_rep) (ProducerBasic.const_rep _)

theorem clauseWord_exact (a b c : Literal) :
    clauseWord (clausePacket a b c) = encodeClause [a,b,c] := by
  simp only [clauseWord,clausePacket,lit1,lit2,lit3,left_pair,right_pair,literalWord_exact,
    encodeClause,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.append_assoc]
  cases a <;> cases b <;> cases c <;> rfl

/-- Renderer for a complete list of already physically emitted raw
    clause row names, indexed by an actual unary cap. The final marker
    is added separately by the ordinary historical SAT verifier. -/
def rawFormula (row cap : Word → Word) (x : Word) : Word :=
  PCMFlattenFull.flatten (tableOf row cap id x)

theorem rawFormula_rep (row cap : Word → Word) (hr : WRep row) (hc : WRep cap) :
    WRep (rawFormula row cap) :=
  PCMWordCompFull.wordComp _ _ PCMFlattenFull.flatten_rep
    (tableOf_rep physicalTable _ _ _ hr hc PCMIdentity.identity_rep)

theorem rawFormula_exact (row cap : Word → Word) (x : Word) (cs : CNF)
    (hlen : cs.length = (cap x).length+1)
    (hrow : ∀ i, i < cs.length →
      row (pairRaw (List.replicate i true) x) = encodeClause (cs.getD i [])) :
    mark (rawFormula row cap x) = encodeCNF cs := by
  rw [rawFormula,tableOf_exact,PCMFlattenFull.flatten_encoded]
  simp only [id_eq,mark,encodeCNF]
  congr 1
  congr 1
  apply List.ext_get
  · simp [hlen]
  · intro i hi hj
    have hh : i < cs.length := by simpa using hj
    simp only [List.get_eq_getElem,List.getElem_map,List.getElem_range]
    rw [hrow i hh]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]

#print axioms physicalTable
#print axioms signQuery_rep
#print axioms signWord_rep
#print axioms strokes_rep
#print axioms strokes_exact
#print axioms literalWord_rep
#print axioms literalWord_exact
#print axioms clauseWord_rep
#print axioms clauseWord_exact
#print axioms rawFormula_rep
#print axioms rawFormula_exact
end
end ATG.PaperII.NativeHistoricalRenderer2437
