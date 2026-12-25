import PaperIIControllerTimedPost
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerTimedNative
open PaperI.Native PCMKernelClosure PCMWordCompFull
open ControllerRepOn ControllerWordOps
open CanonicalClockNative (U)
open Loader PCMPermitTableAlgebra
noncomputable section

variable {D:Input→Prop}

def commit (x:Input):Bool:=PCMPreCommit.isCommit x.P (state x)
theorem b_commit:B D commit:=by
  obtain ⟨F,hF,eF⟩:=nr_lt (D:=D) n_state n_lim
  obtain ⟨G,hG,eG⟩:=nr_eq (D:=D) n_rowP (nr_const 130)
  refine ⟨fun w=>!F w && G w,PCMConjunctionFull.conjunction _ _
    (PCMBooleanClosure.complement _ hF) hG,?_⟩
  intro x hx
  change (!F (enc x) && G (enc x))=_
  rw [eF x hx,eG x hx]
  unfold commit PCMPreCommit.isCommit lim rowP
  by_cases h:state x<PCMSourceSimulator.limit x.P <;> simp [h,lim,show state x≥PCMSourceSimulator.limit x.P ↔ ¬state x<PCMSourceSimulator.limit x.P by omega]

def timed (x:Input):PCMDecisionTwin.Action:=PCMTimedSimulator.action x.P (state x) (inp x) (work x) (timer x)
structure TimedOn (D:Input→Prop):Prop where
  dest:N D (fun x=>(timed x).dest)
  inputMove:N D (fun x=>(timed x).inputMove)
  write:N D (fun x=>(timed x).write)
  workMove:N D (fun x=>(timed x).workMove)
  write2:N D (fun x=>(timed x).write2)
  workMove2:N D (fun x=>(timed x).workMove2)

theorem timed_on (hLive:∀ x,D x→ live x):TimedOn D:=by
  let p:=fun x:Input=>timer x=0
  let g:=fun x:Input=>PCMSourceSimulator.action x.P (state x) (inp x) (work x)
  have hp:B D (fun x=>decide (p x)):=nr_eq n_timer (nr_const 0)
  have hg:CounterOn (fun x=>D x∧¬p x) g:=source_counter (fun x hx=>hLive x hx.1)
  have hTimer:N (fun x=>D x∧¬p x) (fun x=>if commit x then 2 else 1):=
    nr_ite b_commit (nr_const 2) (nr_const 1)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact nr_congr (nr_if hp (nr_add n_total (nr_const 1)) hg.dest) (fun x hx=>by
      by_cases h:p x <;> simp [timed,PCMTimedSimulator.action,p,h,g,total,PCMSourceSimulator.spec])
  · exact nr_congr (nr_if hp (nr_const 1) hg.inputMove) (fun x hx=>by by_cases h:p x <;> simp [timed,PCMTimedSimulator.action,p,h,g])
  · exact nr_congr (nr_if hp n_work hg.write) (fun x hx=>by by_cases h:p x <;> simp [timed,PCMTimedSimulator.action,p,h,g])
  · exact nr_congr (nr_if hp (nr_const 1) hg.workMove) (fun x hx=>by by_cases h:p x <;> simp [timed,PCMTimedSimulator.action,p,h,g])
  · exact nr_congr n_timer (fun x hx=>by unfold timed PCMTimedSimulator.action;split <;> rfl)
  · exact nr_congr (nr_if hp (nr_const 1) hTimer) (fun x hx=>by by_cases h:p x <;> simp [timed,PCMTimedSimulator.action,p,h,commit])

theorem timed_legal (x:Input)(hx:live x):
    PCMTwoClockWrapper.LegalAction (total x) (timed x):=by
  exact (PCMTimedSimulator.spec x.P).legal _ _ _ _ (state_bound x hx) (inp_bound x) (work_bound x) (timer_bound x)

theorem row_bits_on:W live (fun x=>rowBits .decision (total x)
    (PCMDecisionTwin.row (PCMTimedSimulator.spec x.P) (state x) (inp x) (work x) (timer x))):=by
  have ht:=timed_on (D:=live) (fun _ hx=>hx)
  have hD:W live (fun x=>beBits (width (total x)) (timed x).dest):=wr_binary ht.dest (nr_width n_total)
    (fun x hx=>(timed_legal x hx).1.trans_lt (width_bound _))
  have h0:W live (fun x=>beBits 2 (timed x).write):=wr_binary ht.write (nr_const 2)
    (fun x hx=>(timed_legal x hx).2.2.1.trans (by decide))
  have h1:W live (fun x=>beBits 2 (timed x).write2):=wr_binary ht.write2 (nr_const 2)
    (fun x hx=>(timed_legal x hx).2.2.2.2.1.trans (by decide))
  have hI:W live (fun x=>beBits 2 (timed x).inputMove):=wr_binary ht.inputMove (nr_const 2)
    (fun x hx=>(timed_legal x hx).2.1.trans (by decide))
  have hM:W live (fun x=>beBits 2 (timed x).workMove):=wr_binary ht.workMove (nr_const 2)
    (fun x hx=>(timed_legal x hx).2.2.2.1.trans (by decide))
  have hM2:W live (fun x=>beBits 2 (timed x).workMove2):=wr_binary ht.workMove2 (nr_const 2)
    (fun x hx=>(timed_legal x hx).2.2.2.2.2.trans (by decide))
  refine wr_congr (wr_append hD (wr_append h0 (wr_append h1 (wr_append (wr_const (beBits 2 0))
    (wr_append (wr_const (beBits 2 0)) (wr_append (wr_const (beBits 2 0))
    (wr_append hI (wr_append hM (wr_append hM2 (wr_const (beBits 2 1++beBits 2 1++beBits 2 1))))))))))) ?_
  intro x hx
  simp [timed,PCMDecisionTwin.row,rowBits,blocks,PCMTimedSimulator.spec,List.append_assoc]

def totalCount:WF:=plus (times (num PCMSourceSimulator.readWidth) PCMCodeShape.qWord)
  (times (num PCMSourceSimulator.rowWidth) (times (num 972) PCMCodeShape.qWord))
theorem totalCount_rep:WRep totalCount:=plus_rep _ _ (times_rep _ _ (num_rep _) PCMCodeShape.qWord_rep)
  (times_rep _ _ (num_rep _) (times_rep _ _ (num_rep _) PCMCodeShape.qWord_rep))
theorem totalCount_exact (P:PCMDecisionFull.Spec):
    totalCount (markedCode .decision (PCMDecisionFull.code P))=U (PCMSourceSimulator.q P):=by
  let E:=markedCode .decision (PCMDecisionFull.code P)
  have hQ:PCMCodeShape.qWord E=U P.q:=ControllerRelocateBlock.qWord_exact _ (PCMDecisionFull.code_legal P)
  have hA:times (num PCMSourceSimulator.readWidth) PCMCodeShape.qWord E=U (PCMSourceSimulator.limit P):=by
    rw [times_U,hQ];simp [num,U,PCMSourceSimulator.limit,PCMSourceSimulator.readBase]
  have hB:times (num 972) PCMCodeShape.qWord E=U (972*P.q):=by rw [times_U,hQ];simp [num,U]
  have hC:times (num PCMSourceSimulator.rowWidth) (times (num 972) PCMCodeShape.qWord) E=
      U (PCMSourceSimulator.rowWidth*(972*P.q)):=by rw [times_U,hB];simp [num,U]
  exact plus_U _ _ _ _ _ hA hC

def rowBound:WF:=dec (times totalCount (num 972))
theorem rowBound_rep:WRep rowBound:=dec_rep _ (times_rep _ _ totalCount_rep (num_rep _))
theorem rowBound_exact (P:PCMDecisionFull.Spec):
    (rowBound (markedCode .decision (PCMDecisionFull.code P))).length+1=PCMSourceSimulator.q P*972:=by
  rw [rowBound,dec,times_U,totalCount_exact]
  simp only [num,U,List.length_replicate,PCMRecordHeadStep.predWord_unary]
  have h:0<PCMSourceSimulator.q P:=(PCMSourceSimulator.spec P).pos
  omega

theorem serialize_rep_exact:∃ f:Word→Word,WRep f ∧ ∀ P:PCMDecisionFull.Spec,
    f (markedCode .decision (PCMDecisionFull.code P))=markedCode .decision (PCMDecisionTwin.code (PCMTimedSimulator.spec P)):=by
  obtain ⟨r,hr,eR⟩:=row_bits_on
  let body:=fun w=>PCMFlattenFull.flatten (tableOf r rowBound id w)
  have hb:WRep body:=wordComp PCMFlattenFull.flatten (tableOf r rowBound id) PCMFlattenFull.flatten_rep
    (tableOf_rep PCMPermitTableFull.table _ _ _ hr rowBound_rep PCMIdentity.identity_rep)
  let header:=plus totalCount (fun _=>[false])
  have hh:WRep header:=plus_rep _ _ totalCount_rep (ProducerBasic.const_rep _)
  let f:=fun w=>mark (header w++body w)
  refine ⟨f,wordComp mark (fun w=>header w++body w) PCMMarker.marker_rep (ProducerClockFields.append_rep _ _ hh hb),?_⟩
  intro P
  let E:=markedCode .decision (PCMDecisionFull.code P)
  have hHeader:header E=U (PCMSourceSimulator.q P)++[false]:=by unfold header plus E;rw [totalCount_exact]
  have hBody:body E=bodyBits .decision (PCMSourceSimulator.q P) (PCMDecisionTwin.code (PCMTimedSimulator.spec P)).rows:=by
    unfold body E
    rw [tableOf_exact,rowBound_exact,PCMFlattenFull.flatten_encoded]
    unfold bodyBits blocks PCMDecisionTwin.code
    simp only [PCMTimedSimulator.spec,PCMSourceSimulator.spec,List.map_map,id_eq,Function.comp_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    have hx:live ⟨P,j⟩:=List.mem_range.mp hj
    have h:=eR ⟨P,j⟩ hx
    have he : j % 972 % 243 = j % 243 := by omega
    simpa [enc,state,inp,work,timer,total,U,he,PCMTimedSimulator.spec,PCMSourceSimulator.spec] using h
  change mark (header E++body E)=_
  rw [hHeader,hBody]
  change mark (U (PCMSourceSimulator.q P)++[false]++_)=mark (U (PCMSourceSimulator.q P)++false::_)
  simp [List.append_assoc,PCMDecisionTwin.code,PCMTimedSimulator.spec,PCMSourceSimulator.spec]

#print axioms b_commit
#print axioms timed_on
#print axioms timed_legal
#print axioms row_bits_on
#print axioms totalCount_rep
#print axioms totalCount_exact
#print axioms rowBound_exact
#print axioms serialize_rep_exact
end
end ATG.PaperII.ControllerTimedNative
