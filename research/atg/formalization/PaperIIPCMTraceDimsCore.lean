import PaperIIPCMTraceDimArithmetic
set_option maxHeartbeats 500000
namespace ATG.PaperII.PCMTraceDims
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack PCMRecordCompose
open PCMRecordHeadStep PCMRecordSlices PCMRecordLengthOrder PCMUnaryProduct PCMEnum

/-- Input layout [unary q, literal raw F, unary T, marked packed trace,
unary selected row index]. Numeric widths are constructed as unary
polynomial dimension products; no exponent of an untrusted field. -/
def qPlus (w:Word):Word:=nth 0 w++[true,true]
def nPlus (w:Word):Word:=nth 1 w++[true,true]
def tPlus (w:Word):Word:=nth 2 w++[true]
def widthWord (w:Word):Word:=wordAt (nth 0 w).length++[true]
def rankLength : Word→Word:=mulWord qPlus widthWord
def rowLength (k:Kind):Word→Word :=
  addWord (addWord qPlus nPlus)
    (mulWord (fun _=>List.replicate (3*tapes k+(if k=.search then 2 else 0)) true) tPlus)
def traceLength (k:Kind):Word→Word:=addWord rankLength (mulWord tPlus (rowLength k))

theorem qPlus_rep:WRep qPlus:=
  ProducerClockFields.append_rep (nth 0) (fun _=>[true,true]) (nth_rep 0) (ProducerBasic.const_rep [true,true])
theorem nPlus_rep:WRep nPlus:=
  ProducerClockFields.append_rep (nth 1) (fun _=>[true,true]) (nth_rep 1) (ProducerBasic.const_rep [true,true])
theorem tPlus_rep:WRep tPlus:=
  ProducerClockFields.append_rep (nth 2) (fun _=>[true]) (nth_rep 2) (ProducerBasic.const_rep [true])
theorem widthWord_rep:WRep widthWord:=
  ProducerClockFields.append_rep (fun w=>wordAt (nth 0 w).length) (fun _=>[true])
    (PCMWordCompFull.wordComp (fun w=>wordAt w.length) (nth 0) PCMOrdinalFull.wordAt_rep (nth_rep 0))
    (ProducerBasic.const_rep [true])
theorem rankLength_rep:WRep rankLength:=mulWord_rep qPlus widthWord qPlus_rep widthWord_rep
theorem rowLength_rep (k:Kind):WRep (rowLength k):=
  addWord_rep (addWord qPlus nPlus) (mulWord (fun _=>List.replicate (3*tapes k+(if k=.search then 2 else 0)) true) tPlus)
    (addWord_rep qPlus nPlus qPlus_rep nPlus_rep)
    (mulWord_rep (fun _=>List.replicate (3*tapes k+(if k=.search then 2 else 0)) true) tPlus (ProducerBasic.const_rep _) tPlus_rep)
theorem traceLength_rep (k:Kind):WRep (traceLength k):=
  addWord_rep rankLength (mulWord tPlus (rowLength k)) rankLength_rep (mulWord_rep tPlus (rowLength k) tPlus_rep (rowLength_rep k))

def data (q:Nat) (F:Word) (T:Nat) (w:Word) (i:Nat):Word:=
  encode [List.replicate q true,F,List.replicate T true,w,List.replicate i true]


#print axioms traceLength_rep
end ATG.PaperII.PCMTraceDims
