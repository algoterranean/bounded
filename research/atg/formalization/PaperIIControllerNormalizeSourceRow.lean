import PaperIIControllerWordOps
import PaperIIPCMCodeTable
import PaperIIPCMRecordSensors
import PaperIICanonicalOneHotNative
import PaperIINormalizedSearch

/-! Select the original literal search-table row, with actual input
symbol recovered from a one-hot representation of the virtual head.
No machine run or supplied oracle is used during normalization. -/
set_option maxHeartbeats 500000
namespace ATG.PaperII.ControllerNormalizeSourceRow
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open CanonicalClockNative (U)
open ControllerWordOps ConePack PCMRecordHeadStep

def input (C:Code)(x:Word)(s h off:Nat):Word:=
  encode [markedCode .search C,x,U s,U h,U off]

def xCap:WF:=plus (PCMTraceDims.unaryOf (nth 1)) (num 1)
theorem xCap_rep:WRep xCap:=plus_rep _ _ (PCMTraceDims.unaryOf_rep _ (nth_rep 1)) (num_rep 1)
def hot:WF:=fun w=>CanonicalClockNative.oneHotWord (pairRaw (xCap w) (nth 3 w))
theorem hot_rep:WRep hot:=wordComp CanonicalClockNative.oneHotWord _
  CanonicalClockNative.oneHotWord_rep (PCMPairFull.pair _ _ xCap_rep (nth_rep 3))
def symbol:WF:=fun w=>PCMRecordSensors.inputUnary (pairRaw (nth 1 w) (hot w))
theorem symbol_rep:WRep symbol:=wordComp PCMRecordSensors.inputUnary _
  PCMRecordSensors.inputUnary_rep (PCMPairFull.pair _ _ (nth_rep 1) hot_rep)
def workOff:WF:=ControllerWordOps.div 3 (ControllerWordOps.mod 27 (nth 4))
theorem workOff_rep:WRep workOff:=div_rep _ _ (mod_rep _ _ (nth_rep 4))
def index:WF:=plus (plus (times (nth 2) (num 36)) (times symbol (num 9))) workOff
theorem index_rep:WRep index:=plus_rep _ _ (plus_rep _ _
  (times_rep _ _ (nth_rep 2) (num_rep 36))
  (times_rep _ _ symbol_rep (num_rep 9))) workOff_rep
def selected:WF:=fun w=>PCMCodeRows.rowRecord .search (pairRaw (index w) (nth 0 w))
theorem selected_rep:WRep selected:=wordComp (PCMCodeRows.rowRecord .search) _
  (PCMCodeRows.rowRecord_rep .search) (PCMPairFull.pair _ _ index_rep (nth_rep 0))
theorem fields_exact (C:Code)(x:Word)(s h off:Nat):
    nth 0 (input C x s h off)=markedCode .search C ∧
    nth 1 (input C x s h off)=x ∧ nth 2 (input C x s h off)=U s ∧
    nth 3 (input C x s h off)=U h ∧ nth 4 (input C x s h off)=U off :=
  ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),
    nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩
theorem symbol_exact (C:Code)(x:Word)(s h off:Nat)(hh:h<x.length+2):
    symbol (input C x s h off)=U (inputSymbol x h):=by
  obtain ⟨_,hX,_,hH,_⟩:=fields_exact C x s h off
  have hCap:xCap (input C x s h off)=U (x.length+1):=by
    simp only [xCap,plus,PCMTraceDims.unaryOf,hX,num,U,←List.replicate_add]
  rw [symbol,hot,hX,hCap,hH,CanonicalClockNative.oneHotWord_exact]
  exact PCMRecordSensors.inputUnary_exact x h hh

theorem workOff_exact (C:Code)(x:Word)(s h off:Nat):
    workOff (input C x s h off)=U (off%27/3):=by
  rw [workOff,ControllerWordOps.div,ControllerWordOps.mod,(fields_exact C x s h off).2.2.2.2]
  simp [ControllerUnaryDivision.divConst_exact,ControllerUnaryDivision.modConst_exact,U]

theorem index_exact (C:Code)(x:Word)(s h off:Nat)(hh:h<x.length+2):
    index (input C x s h off)=U (s*36+inputSymbol x h*9+off%27/3):=by
  rw [index,plus,plus,times_U,times_U,(fields_exact C x s h off).2.2.1,
    symbol_exact _ _ _ _ _ hh,workOff_exact]
  simp only [num,U,List.length_replicate,←List.replicate_add]

theorem selected_exact (C:Code)(x:Word)(s h off:Nat)(hc:Legal .search C)
    (hs:s<C.q)(hh:h<x.length+2):
    selected (input C x s h off)=PCMRecordCanonical.codeRecord C.q
      (NormalizedSearch.sourceRow C x s h ((off%27)/3)):=by
  obtain ⟨D,hE,hq,hD,hrows,_⟩:=parseMarked_exact (serialize_exact .search C hc)
  have hcap:C.q≤D.length:=by
    rw [hD];exact (Nat.le_mul_of_pos_right _ (by decide :0<scans .search)).trans
      (Nat.le_mul_of_pos_right _ (by unfold rowWidth width;omega))
  let i:=s*36+inputSymbol x h*9+off%27/3
  have hi:i<C.q*scans .search:=by
    have hsym:=inputSymbol_bound x h
    have hmod:=Nat.mod_lt off (by decide :0<27)
    rw [search_scans];dsimp [i];omega
  have hE':markedCode .search C=mark (U C.q++[false]++D):=by
    simpa [U,List.append_assoc] using hE
  rw [selected,index_exact _ _ _ _ _ hh,(fields_exact C x s h off).1,hE']
  change PCMCodeRows.rowRecord .search (PCMCodeRows.input C.q D i)=_
  rw [PCMCodeTable.code_row_literal _ _ _ _ hcap hD hi]
  unfold NormalizedSearch.sourceRow
  change PCMRecordCanonical.codeRecord C.q (rowFrom .search C.q D i)=
    PCMRecordCanonical.codeRecord C.q (C.rows.getD i (defaultRow C.q))
  rw [hrows]
  have hi' :i<(List.range (C.q*scans .search)).length:=by simpa using hi
  simp [bodyRows,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
#print axioms xCap_rep
#print axioms hot_rep
#print axioms symbol_rep
#print axioms workOff_rep
#print axioms index_rep
#print axioms selected_rep
#print axioms fields_exact
#print axioms symbol_exact
#print axioms workOff_exact
#print axioms index_exact
#print axioms selected_exact
end ATG.PaperII.ControllerNormalizeSourceRow
