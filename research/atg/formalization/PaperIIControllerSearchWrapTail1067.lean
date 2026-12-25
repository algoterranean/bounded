import PaperIIControllerSearchWrapLive1067
set_option maxHeartbeats 500000
namespace ATG.PaperII.ControllerSearchWrapTail1067
open PaperI.Native Loader PCMKernelClosure PCMWordCompFull
open ControllerWordOps
open ControllerStripNative (flattenFields flattenFields_rep flattenFields_exact)
open CanonicalClockNative (U)
open PCMSearchWrapper

def dummy:PCMDecisionTwin.Spec where
  q:=1
  action:=fun _ _ a b=>⟨1,1,a,1,b,1⟩
  pos:=by decide
  legal:=by intros; simp_all

def template (M:Bool)(j:Nat):Row:=
  PCMSearchTwin.row (spec dummy M) (1+j/36) (j%36/9) (j%9/3) (j%3)

theorem tail_action (P:PCMDecisionTwin.Spec)(M:Bool)(s a w v:Nat):
    action P M (P.q+s) a w v=PCMSearchPhase.embed false (P.q-1)
      (action dummy M (1+s) a w v):=by
  have hp:=P.pos
  have h0:P.q-1+1=P.q:=by omega
  by_cases h:s=0
  · subst s
    simp [action,dummy,skip1,PCMSearchPhase.embed];omega
  · by_cases h1:s=1
    · subst s
      simp [action,dummy,q,PCMSearchPhase.embed,show ¬P.q+1<P.q by omega,show P.q+1≠P.q by omega];omega
    · have hlive:¬P.q+s<P.q:=by omega
      have hq:P.q+s≠P.q:=by omega
      have hq1:P.q+s≠P.q+1:=by omega
      have h21:P.q+s<skip2 P↔s<6:=by unfold skip2;omega
      have h22:P.q+s<advanceO P↔s<10:=by unfold advanceO;omega
      have h23:P.q+s<drainO P↔s<13:=by unfold drainO;omega
      have hS1:P.q+s-skip1 P=s-2:=by unfold skip1;omega
      have hS2:P.q+s-skip2 P=s-6:=by unfold skip2;omega
      have hS3:P.q+s-drainO P=s-13:=by unfold drainO;omega
      simp only [action,hlive,hq,hq1,if_false,h21,h22,h23,hS1,hS2,hS3]
      simp only [dummy,show ¬1+s<1 by omega,show 1+s≠1 by omega,show 1+s≠1+1 by omega,if_false,
        skip1,skip2,advanceO,drainO,show 1+s<1+6↔s<6 by omega,
        show 1+s<1+10↔s<10 by omega,show 1+s<1+13↔s<13 by omega,
        show 1+s-(1+2)=s-2 by omega,show 1+s-(1+6)=s-6 by omega,
        show 1+s-(1+13)=s-13 by omega]
      by_cases h6:s<6 <;> by_cases h10:s<10 <;> by_cases h13:s<13 <;>
        cases M <;> simp [h6,h10,h13,phase,PCMSearchPhase.embed,skip1,skip2,drainO,Nat.add_assoc,h0] <;> omega

theorem tail_row (P:PCMDecisionTwin.Spec)(M:Bool)(j:Nat):
    PCMSearchTwin.row (spec P M) (P.q+j/36) (j%36/9) (j%9/3) (j%3)=
      ⟨P.q-1+(template M j).dest,(template M j).actions⟩:=by
  unfold PCMSearchTwin.row template
  simp [spec,tail_action,PCMSearchPhase.embed,PCMSearchTwin.row]

def emit (M:Bool)(j:Nat):WF:=fun w=>
  binary (plus (dec id) (num (template M j).dest)) (widthOf (plus (num 15) id)) w++
    blocks (beBits 2) (template M j).actions

theorem emit_rep (M:Bool)(j:Nat):WRep (emit M j):=by
  apply ProducerClockFields.append_rep
  · exact binary_rep _ _ (plus_rep _ _ (dec_rep _ PCMIdentity.identity_rep) (num_rep _))
      (widthOf_rep _ (plus_rep _ _ (num_rep _) PCMIdentity.identity_rep))
  · exact ProducerBasic.const_rep _

theorem emit_exact (P:PCMDecisionTwin.Spec)(M:Bool)(j:Nat)(hj:j<540):
    emit M j (U P.q)=rowBits .search (q P)
      (PCMSearchTwin.row (spec P M) (P.q+j/36) (j%36/9) (j%9/3) (j%3)):=by
  let x:=U P.q
  let D:WF:=plus (dec id) (num (template M j).dest)
  let Q:WF:=plus (num 15) id
  have hd:D x=U (P.q-1+(template M j).dest):=by
    apply plus_U
    · simp [dec,x,U,PCMRecordHeadStep.predWord_unary]
    · rfl
  have hq:Q x=U (q P):=by
    rw [show q P=15+P.q by unfold q;omega]
    exact plus_U _ _ _ _ _ rfl rfl
  have hw:(widthOf Q x).length=width (q P):=by rw [widthOf_len,hq];simp [U]
  have hrow:=tail_row P M j
  have hlive:P.q+j/36<(spec P M).q:=by change P.q+j/36<P.q+15;omega
  have hlegal:=PCMSearchTwin.row_legal (spec P M) (P.q+j/36) (j%36/9) (j%9/3) (j%3) hlive (by omega) (by omega) (by omega)
  have hdest:P.q-1+(template M j).dest≤q P+1:=by
    have h:=(rowOK_iff _ _ _).mp hlegal
    rw [hrow] at h
    exact h.1
  have hb:(D x).length<2^(widthOf Q x).length:=by rw [hd,hw];simp only [U,List.length_replicate];exact hdest.trans_lt (width_bound _)
  change binary D (widthOf Q) x++blocks (beBits 2) (template M j).actions=_
  rw [binary_exact _ _ _ hb,hd,hw,hrow]
  simp [U,rowBits]

theorem tailBits_rep (M:Bool):WRep (flattenFields ((List.range 540).map (emit M))) :=by
  apply flattenFields_rep
  intro f hf
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hf
  exact emit_rep M j

theorem tailBits_exact (P:PCMDecisionTwin.Spec)(M:Bool):
    flattenFields ((List.range 540).map (emit M)) (U P.q)=
      ((List.range 540).map (fun j=>rowBits .search (q P)
        (PCMSearchTwin.row (spec P M) (P.q+j/36) (j%36/9) (j%9/3) (j%3)))).flatten:=by
  rw [flattenFields_exact]
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  exact emit_exact P M j (List.mem_range.mp hj)

#print axioms emit_exact
#print axioms tailBits_exact
#print axioms tail_row
#print axioms emit_rep
end ATG.PaperII.ControllerSearchWrapTail1067
