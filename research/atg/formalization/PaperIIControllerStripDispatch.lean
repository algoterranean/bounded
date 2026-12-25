import PaperIIControllerWordOps
import PaperIIPCMCodeTable
import PaperIIPCMIndexFull
import PaperIISourceMarkerClosure
set_option maxHeartbeats 600000
namespace ATG.PaperII.ControllerStripNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps ControllerUnaryDivision
open CanonicalClockNative (U)
open ConePack Loader
noncomputable section

def count (E:Word):Word:=PCMCodeShape.qWord E
theorem count_rep:WRep count:=PCMCodeShape.qWord_rep
def newCount:WF:=times (plus count (num 1)) (num 3)
theorem newCount_rep:WRep newCount:=times_rep _ _ (plus_rep _ _ count_rep (num_rep 1)) (num_rep 3)
theorem newCount_exact (C:Code)(hc:Legal .search C):newCount (markedCode .search C)=U ((C.q+1)*3):=by
  have h:count (markedCode .search C)=U C.q:=qSearch_exact C hc
  rw [newCount,times_U,plus_U count (num 1) (markedCode .search C) C.q 1 h rfl]
  simp [num,U]

def input (C:Code)(j:Nat):Word:=pairRaw (U j) (markedCode .search C)
def st:WF:=div 3 (div 36 left)
theorem st_rep:WRep st:=div_rep _ _ (div_rep _ _ PCMLeft.left_rep)
def filt:WF:=mod 3 (div 36 left)
theorem filt_rep:WRep filt:=mod_rep _ _ (div_rep _ _ PCMLeft.left_rep)
def off:WF:=mod 36 left
theorem off_rep:WRep off:=mod_rep _ _ PCMLeft.left_rep
def q:WF:=fun w=>count (right w)
theorem q_rep:WRep q:=wordComp count right count_rep PCMRight.right_rep
def Q:WF:=fun w=>newCount (right w)
theorem Q_rep:WRep Q:=wordComp newCount right newCount_rep PCMRight.right_rep
def live:Word→Bool:=lt st q
theorem live_rep:BRep live:=lt_rep _ _ st_rep q_rep
def ordinal:WF:=plus (times st (num 36)) off
theorem ordinal_rep:WRep ordinal:=plus_rep _ _ (times_rep _ _ st_rep (num_rep 36)) off_rep
def rowTable:WF:=fun w=>PCMCodeTable.rows .search (right w)
theorem rowTable_rep:WRep rowTable:=wordComp (PCMCodeTable.rows .search) right (PCMCodeTable.rows_rep .search) PCMRight.right_rep
def oldRow:WF:=fun w=>PCMIndexFull.lookup (pairRaw (ordinal w) (rowTable w))
theorem oldRow_rep:WRep oldRow:=wordComp PCMIndexFull.lookup (fun w=>pairRaw (ordinal w) (rowTable w))
  PCMIndexFull.lookup_rep (PCMPairFull.pair _ _ ordinal_rep rowTable_rep)
def act (i:Nat):WF:=fun w=>nth (i+1) (oldRow w)
theorem act_rep (i:Nat):WRep (act i):=wordComp (nth (i+1)) oldRow (nth_rep _) oldRow_rep
def oldDest:WF:=readDest q oldRow
theorem oldDest_rep:WRep oldDest:=readDest_rep _ _ q_rep oldRow_rep

theorem dispatch_exact (C:Code)(j:Nat)(hc:Legal .search C):
    st (input C j)=U (j/36/3) ∧ filt (input C j)=U (j/36%3) ∧
    off (input C j)=U (j%36) ∧ q (input C j)=U C.q ∧ Q (input C j)=U ((C.q+1)*3) :=by
  have hL:left (input C j)=U j:=left_pair _ _
  have hR:right (input C j)=markedCode .search C:=right_pair _ _
  have h0:div 36 left (input C j)=U (j/36):=by rw [div,hL,divConst_exact _ _ (by decide)];simp [U]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [st,div,h0,divConst_exact _ _ (by decide)];simp [U]
  · rw [filt,mod,h0,modConst_exact _ _ (by decide)];simp [U]
  · rw [off,mod,hL,modConst_exact _ _ (by decide)];simp [U]
  · rw [q,hR,count,qSearch_exact _ hc]
  · rw [Q,hR,newCount_exact _ hc]

theorem live_exact (C:Code)(j:Nat)(hc:Legal .search C):
    live (input C j)=true ↔ j/36/3<C.q:=by
  obtain ⟨hs,hf,ho,hq,hQ⟩:=dispatch_exact C j hc
  rw [live,lt,PCMNativeUnpair1065.less_exact,hs,hq]
  simp [U]

def sourceRow (C:Code)(j:Nat):Row:=C.rows.getD (j/36/3*36+j%36) (defaultRow C.q)

theorem sourceRow_mem (C:Code)(j:Nat)(hc:Legal .search C)(hs:j/36/3<C.q):
    sourceRow C j∈C.rows:=by
  unfold sourceRow
  apply getD_mem
  rw [hc.2.1,search_scans]
  omega

theorem oldRow_exact (C:Code)(j:Nat)(hc:Legal .search C)(hs:j/36/3<C.q):
    oldRow (input C j)=PCMRecordCanonical.codeRecord C.q (sourceRow C j):=by
  let w:=input C j
  obtain ⟨hS,hF,hO,hQ,hBig⟩:=dispatch_exact C j hc
  have ho:ordinal w=U (j/36/3*36+j%36):=by
    have hT:times st (num 36) w=U (j/36/3*36):=by rw [times_U,hS];simp [num,U]
    exact plus_U _ _ _ _ _ hT hO
  have hR:rowTable w=encode (C.rows.map (PCMRecordCanonical.codeRecord C.q)):=by
    unfold rowTable w input
    rw [right_pair,PCMCodeTable.rows_exact _ _ _ (serialize_exact _ _ hc)]
  have hi:j/36/3*36+j%36<C.rows.length:=by rw [hc.2.1,search_scans];omega
  change PCMIndexFull.lookup (pairRaw (ordinal w) (rowTable w))=_
  rw [ho,hR,PCMIndexFull.lookup_encoded]
  simp [U,List.getElem?_map,List.getElem?_eq_getElem hi,sourceRow,List.getD_eq_getElem?_getD]

theorem oldDest_exact (C:Code)(j:Nat)(hc:Legal .search C)(hs:j/36/3<C.q):
    oldDest (input C j)=U (sourceRow C j).dest:=by
  have hgood:rowOK .search C.q (sourceRow C j)=true:=hc.2.2 _ (sourceRow_mem _ _ hc hs)
  exact readDest_exact _ _ _ _ _ (dispatch_exact C j hc).2.2.2.1 (oldRow_exact C j hc hs)
    ((rowOK_iff _ _ _).mp hgood).1

theorem act_exact (C:Code)(j i:Nat)(hc:Legal .search C)(hs:j/36/3<C.q)(hi:i<6):
    act i (input C j)=beBits 2 ((sourceRow C j).actions.getD i 0):=by
  have hgood:rowOK .search C.q (sourceRow C j)=true:=hc.2.2 _ (sourceRow_mem _ _ hc hs)
  have hlen:(sourceRow C j).actions.length=6:=(rowOK_iff _ _ _).mp hgood |>.2.1
  have h':i<(sourceRow C j).actions.length:=by omega
  rw [act,oldRow_exact _ _ hc hs,PCMRecordCanonical.action_nth _ _ _ h']

#print axioms newCount_exact
#print axioms dispatch_exact
#print axioms live_exact
#print axioms sourceRow_mem
#print axioms oldRow_exact
#print axioms oldDest_exact
#print axioms act_exact
end
end ATG.PaperII.ControllerStripNative
