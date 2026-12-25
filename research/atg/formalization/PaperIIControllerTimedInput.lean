import PaperIIControllerRepOn
import PaperIIControllerRelocateBlock
import PaperIIControllerSearchBuffer
import PaperIIPCMTimedSimulator
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerTimedNative
open PaperI.Native PCMKernelClosure PCMWordCompFull PCMRecordFields
open ControllerRepOn ControllerWordOps
open CanonicalClockNative (U)
open Loader ConePack
noncomputable section

structure Input where
  P : PCMDecisionFull.Spec
  j : Nat

def enc (x:Input):Word:=pairRaw (U x.j) (markedCode .decision (PCMDecisionFull.code x.P))
def live (x:Input):Prop:=x.j<(PCMTimedSimulator.spec x.P).q*972
def state (x:Input):Nat:=x.j/972
def inp (x:Input):Nat:=x.j%972/243
def work (x:Input):Nat:=x.j%243/81
def timer (x:Input):Nat:=x.j%81/27

abbrev N (D:Input→ Prop)(f:Input→ Nat):Prop:=NR enc D f
abbrev W (D:Input→ Prop)(f:Input→ Word):Prop:=WR enc D f
abbrev B (D:Input→ Prop)(f:Input→ Bool):Prop:=BR enc D f

variable {D:Input→ Prop}

theorem n_j:N D (fun x=>x.j):=⟨left,PCMLeft.left_rep,fun x hx=>left_pair _ _⟩
theorem n_q:N D (fun x=>x.P.q):=by
  refine ⟨fun w=>PCMCodeShape.qWord (right w),
    wordComp PCMCodeShape.qWord right PCMCodeShape.qWord_rep PCMRight.right_rep,?_⟩
  intro x hx
  change PCMCodeShape.qWord (right (enc x))=U x.P.q
  rw [enc,right_pair]
  exact ControllerRelocateBlock.qWord_exact _ (PCMDecisionFull.code_legal _)
theorem n_state:N D state:=nr_div n_j 972 (by decide)
theorem n_inp:N D inp:=nr_div (nr_mod n_j 972 (by decide)) 243 (by decide)
theorem n_work:N D work:=nr_div (nr_mod n_j 243 (by decide)) 81 (by decide)
theorem n_timer:N D timer:=nr_div (nr_mod n_j 81 (by decide)) 27 (by decide)

theorem state_bound (x:Input)(hx:live x):state x<(PCMTimedSimulator.spec x.P).q:=by
  unfold live state at *;omega
theorem inp_bound (x:Input):inp x<4:=by unfold inp;omega
theorem work_bound (x:Input):work x<3:=by unfold work;omega
theorem timer_bound (x:Input):timer x<3:=by unfold timer;omega

def rowAt (P:PCMDecisionFull.Spec)(r:Nat):Row:=
  PCMDecisionFull.row P (r/972) (r%972/243) (r%243/81) (r%81/27) (r%27/9) (r%9/3) (r%3)
theorem rowAt_index (P:PCMDecisionFull.Spec)(r:Nat)(hr:r<972*P.q):
    (PCMDecisionFull.code P).rows.getD r ⟨0,[]⟩=rowAt P r:=by
  unfold PCMDecisionFull.code rowAt
  have hi:r<P.q*972:=by omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]
theorem rowAt_legal (P:PCMDecisionFull.Spec)(r:Nat)(hr:r<972*P.q):
    rowOK .decision P.q (rowAt P r)=true:=
  PCMDecisionFull.row_legal _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem w_codeRows:W D (fun x=>encode ((PCMDecisionFull.code x.P).rows.map (PCMRecordCanonical.codeRecord x.P.q))):=by
  refine ⟨fun w=>PCMCodeTable.rows .decision (right w),
    wordComp (PCMCodeTable.rows .decision) right (PCMCodeTable.rows_rep .decision) PCMRight.right_rep,?_⟩
  intro x hx
  change PCMCodeTable.rows .decision (right (enc x))=encode ((PCMDecisionFull.code x.P).rows.map (PCMRecordCanonical.codeRecord x.P.q))
  rw [enc,right_pair]
  exact PCMCodeTable.rows_exact _ _ _ (serialize_exact _ _ (PCMDecisionFull.code_legal _))

theorem w_sourceRow {r:Input→ Nat}(hr:N D r)(hR:∀ x,D x→ r x<972*x.P.q):
    W D (fun x=>PCMRecordCanonical.codeRecord x.P.q (rowAt x.P (r x))):=by
  have hL:∀ x,D x→ r x<((PCMDecisionFull.code x.P).rows.map (PCMRecordCanonical.codeRecord x.P.q)).length:=by
    intro x hx
    have h:=hR x hx
    simp [PCMDecisionFull.code];omega
  refine wr_congr (wr_lookup hr w_codeRows hL) (fun x hx=>?_ )
  have hi:r x<(PCMDecisionFull.code x.P).rows.length:=by
    have h:=hR x hx
    simp [PCMDecisionFull.code];omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi]
  simp only [Option.map_some,Option.getD_some]
  have he:=rowAt_index x.P (r x) (hR x hx)
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at he
  simpa using congrArg (PCMRecordCanonical.codeRecord x.P.q) he

theorem n_sourceDest {r:Input→ Nat}(hr:N D r)(hR:∀ x,D x→ r x<972*x.P.q):
    N D (fun x=>(rowAt x.P (r x)).dest):=by
  obtain ⟨F,hF,eF⟩:=n_q (D:=D)
  obtain ⟨G,hG,eG⟩:=w_sourceRow hr hR
  refine ⟨readDest F G,readDest_rep _ _ hF hG,fun x hx=>?_⟩
  exact readDest_exact _ _ _ _ _ (eF x hx) (eG x hx)
    ((rowOK_iff _ _ _).mp (rowAt_legal _ _ (hR x hx))).1

def tritRead (w:Word):Word:=if w==beBits 2 1 then U 1 else if w==beBits 2 2 then U 2 else U 0
theorem tritRead_rep:WRep tritRead:=PCMConditionalWord.ifWord_rep _ _ _ (PCMRecordLocal.eqConst_rep _) (ProducerBasic.const_rep _)
  (PCMConditionalWord.ifWord_rep _ _ _ (PCMRecordLocal.eqConst_rep _) (ProducerBasic.const_rep _) (ProducerBasic.const_rep _))
theorem tritRead_exact (a:Nat)(ha:a<3):tritRead (beBits 2 a)=U a:=by
  have h:a=0∨a=1∨a=2:=by omega
  rcases h with rfl|rfl|rfl <;> decide

theorem n_sourceAct {r i:Input→ Nat}(hr:N D r)(hi:N D i)
    (hR:∀ x,D x→ r x<972*x.P.q)(hI:∀ x,D x→ i x<11):
    N D (fun x=>(rowAt x.P (r x)).actions.getD (i x) 0):=by
  let L:=fun x:Input=>beBits (width x.P.q) (rowAt x.P (r x)).dest::(rowAt x.P (r x)).actions.map (beBits 2)
  have hL:W D (fun x=>encode (L x)):=w_sourceRow hr hR
  have hIndex:N D (fun x=>i x+1):=nr_add hi (nr_const 1)
  have hBound:∀ x,D x→ i x+1<(L x).length:=by
    intro x hx
    have hn:=((rowOK_iff _ _ _).mp (rowAt_legal _ _ (hR x hx))).2.1
    have h:=hI x hx
    change (rowAt x.P (r x)).actions.length=11 at hn
    simp [L,hn];omega
  have hField:=wr_lookup hIndex hL hBound
  have hEq:∀ x,D x→ (L x).getD (i x+1) []=beBits 2 ((rowAt x.P (r x)).actions.getD (i x) 0):=by
    intro x hx
    have hn:=((rowOK_iff _ _ _).mp (rowAt_legal _ _ (hR x hx))).2.1
    change (rowAt x.P (r x)).actions.length=11 at hn
    have hi':i x<(rowAt x.P (r x)).actions.length:=by have h:=hI x hx;omega
    simp [L,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi']
  have hVal:=wr_comp (wr_congr hField hEq) tritRead tritRead_rep
  refine wr_congr hVal (fun x hx=>?_ )
  exact tritRead_exact _ (PCMRecordTransition.act_bound _ _ _ (rowAt_legal _ _ (hR x hx)) _)

theorem rowAt_fields (P:PCMDecisionFull.Spec)(r:Nat):
    let a:=PCMSourceSimulator.sourceRow P r
    rowAt P r=⟨a.dest,[a.write1,a.write2,a.write3,a.write4,a.write5,a.inputMove,
      a.move1,a.move2,a.move3,a.move4,a.move5]⟩:=rfl

#print axioms n_j
#print axioms n_q
#print axioms n_state
#print axioms n_inp
#print axioms n_work
#print axioms n_timer
#print axioms state_bound
#print axioms inp_bound
#print axioms work_bound
#print axioms timer_bound
#print axioms rowAt_index
#print axioms rowAt_legal
#print axioms w_codeRows
#print axioms w_sourceRow
#print axioms n_sourceDest
#print axioms tritRead_rep
#print axioms tritRead_exact
#print axioms n_sourceAct
#print axioms rowAt_fields
end
end ATG.PaperII.ControllerTimedNative
