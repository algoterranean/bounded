import PaperIIControllerWordOps
import PaperIIPCMPolynomialClock

/-! Native uniform literal action generation for all ordinary unary
polynomial clock degrees. The fixed controller phase dispatch only
computes table data; no source execution or timer simulation appears
in the serializer. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerPolynomialClockRows
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps ControllerUnaryDivision
open CanonicalClockNative (U)
open ConePack PCMRecordHeadStep

def input (s a w v:Nat):Word:=encode [U s,U a,U w,U v]
def actWord (r:PCMDecisionTwin.Action):Word:=
  encode [U r.dest,U r.inputMove,U r.write,U r.workMove,U r.write2,U r.workMove2]

def mk (d a w m v n:WF):WF:=packFields [d,a,w,m,v,n]
theorem mk_rep (d a w m v n:WF)(hd:WRep d)(ha:WRep a)(hw:WRep w)(hm:WRep m)(hv:WRep v)(hn:WRep n):WRep (mk d a w m v n):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

def stage:WF:=div 5 (dec (dec (nth 0)))
theorem stage_rep:WRep stage:=div_rep _ _ (dec_rep _ (dec_rep _ (nth_rep _)))
def phase:WF:=mod 5 (dec (dec (nth 0)))
theorem phase_rep:WRep phase:=mod_rep _ _ (dec_rep _ (dec_rep _ (nth_rep _)))
def state (j:Nat):WF:=plus (times stage (num 5)) (num (2+j))
theorem state_rep (j:Nat):WRep (state j):=plus_rep _ _ (times_rep _ _ stage_rep (num_rep _)) (num_rep _)
def even:Word→Bool:=eq (mod 2 stage) (num 0)
theorem even_rep:BRep even:=eq_rep _ _ (mod_rep _ _ stage_rep) (num_rep _)

def branch (p:Nat)(w v:WF):WF:=
  if p=0 then
    sel (eq w (num 1)) (mk (state 0) (num 1) w (num 2) (num 1) (num 2))
      (mk (sel (eq (nth 1) (num 3)) (state 2) (state 1)) (num 1) w (num 0) v (num 1))
  else if p=1 then
    sel (eq w (num 2)) (mk (state 0) (num 2) w (num 2) v (num 1))
      (mk (state 1) (num 1) w (num 0) v (num 1))
  else if p=2 then
    sel (eq w (num 2)) (mk (state 3) (num 1) w (num 2) v (num 1))
      (mk (state 2) (num 1) (num 0) (num 0) v (num 1))
  else if p=3 then
    sel (eq v (num 2)) (mk (state 4) (num 1) w (num 1) v (num 2))
      (mk (state 3) (num 1) w (num 1) v (num 0))
  else
    sel (eq (nth 1) (num 0)) (mk (state 5) (num 1) w (num 1) v (num 1))
      (mk (state 4) (num 0) w (num 1) v (num 1))

theorem branch_rep (p:Nat)(w v:WF)(hw:WRep w)(hv:WRep v):WRep (branch p w v):=by
  unfold branch
  split
  · exact (sel_rep _ _ _ (eq_rep _ _ hw (num_rep 1)) (mk_rep _ _ _ _ _ _ (state_rep 0) (num_rep 1) hw (num_rep 2) (num_rep 1) (num_rep 2)) (mk_rep _ _ _ _ _ _ (sel_rep _ _ _ (eq_rep _ _ (nth_rep 1) (num_rep 3)) (state_rep 2) (state_rep 1)) (num_rep 1) hw (num_rep 0) hv (num_rep 1)))
  · split
    · exact (sel_rep _ _ _ (eq_rep _ _ hw (num_rep 2)) (mk_rep _ _ _ _ _ _ (state_rep 0) (num_rep 2) hw (num_rep 2) hv (num_rep 1)) (mk_rep _ _ _ _ _ _ (state_rep 1) (num_rep 1) hw (num_rep 0) hv (num_rep 1)))
    · split
      · exact (sel_rep _ _ _ (eq_rep _ _ hw (num_rep 2)) (mk_rep _ _ _ _ _ _ (state_rep 3) (num_rep 1) hw (num_rep 2) hv (num_rep 1)) (mk_rep _ _ _ _ _ _ (state_rep 2) (num_rep 1) (num_rep 0) (num_rep 0) hv (num_rep 1)))
      · split
        · exact (sel_rep _ _ _ (eq_rep _ _ hv (num_rep 2)) (mk_rep _ _ _ _ _ _ (state_rep 4) (num_rep 1) hw (num_rep 1) hv (num_rep 2)) (mk_rep _ _ _ _ _ _ (state_rep 3) (num_rep 1) hw (num_rep 1) hv (num_rep 0)))
        · exact (sel_rep _ _ _ (eq_rep _ _ (nth_rep 1) (num_rep 0)) (mk_rep _ _ _ _ _ _ (state_rep 5) (num_rep 1) hw (num_rep 1) hv (num_rep 1)) (mk_rep _ _ _ _ _ _ (state_rep 4) (num_rep 0) hw (num_rep 1) hv (num_rep 1)))

def phaseRecord (w v:WF):WF:=sel (eq phase (num 0)) (branch 0 w v)
  (sel (eq phase (num 1)) (branch 1 w v)
    (sel (eq phase (num 2)) (branch 2 w v)
      (sel (eq phase (num 3)) (branch 3 w v) (branch 4 w v))))
theorem phaseRecord_rep (w v:WF)(hw:WRep w)(hv:WRep v):WRep (phaseRecord w v):=by
  unfold phaseRecord
  exact sel_rep _ _ _ (eq_rep _ _ phase_rep (num_rep 0)) (branch_rep 0 w v hw hv)
    (sel_rep _ _ _ (eq_rep _ _ phase_rep (num_rep 1)) (branch_rep 1 w v hw hv)
      (sel_rep _ _ _ (eq_rep _ _ phase_rep (num_rep 2)) (branch_rep 2 w v hw hv)
        (sel_rep _ _ _ (eq_rep _ _ phase_rep (num_rep 3)) (branch_rep 3 w v hw hv) (branch_rep 4 w v hw hv))))

def swapRecord:WF:=packFields [nth 0,nth 1,nth 4,nth 5,nth 2,nth 3]
theorem swapRecord_rep:WRep swapRecord:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> exact nth_rep _
def action:WF:=sel (eq (nth 0) (num 0)) (mk (num 1) (num 1) (num 2) (num 2) (num 2) (num 2))
  (sel (eq (nth 0) (num 1)) (mk (num 2) (num 1) (num 1) (num 1) (nth 3) (num 1))
    (sel even (phaseRecord (nth 2) (nth 3)) (fun w=>swapRecord (phaseRecord (nth 3) (nth 2) w))))
theorem action_rep:WRep action:=by
  unfold action
  apply sel_rep
  · exact eq_rep _ _ (nth_rep _) (num_rep _)
  · apply mk_rep <;> exact num_rep _
  · apply sel_rep
    · exact eq_rep _ _ (nth_rep _) (num_rep _)
    · apply mk_rep <;> first | exact num_rep _ | exact nth_rep _
    · exact sel_rep _ _ _ even_rep (phaseRecord_rep _ _ (nth_rep _) (nth_rep _))
        (wordComp swapRecord _ swapRecord_rep (phaseRecord_rep _ _ (nth_rep _) (nth_rep _)))

theorem nth0 (s a w v:Nat):nth 0 (input s a w v)=U s:=nth_encode _ _ (by simp)
theorem nth1 (s a w v:Nat):nth 1 (input s a w v)=U a:=nth_encode _ _ (by simp)
theorem nth2 (s a w v:Nat):nth 2 (input s a w v)=U w:=nth_encode _ _ (by simp)
theorem nth3 (s a w v:Nat):nth 3 (input s a w v)=U v:=nth_encode _ _ (by simp)

theorem stage_exact (s a w v:Nat):stage (input s a w v)=U ((s-2)/5):=by
  simp only [stage,div,dec,nth0,U,PCMRecordHeadStep.predWord_unary]
  rw [divConst_exact _ _ (by decide)]
  simp [U]; omega
theorem phase_exact (s a w v:Nat):phase (input s a w v)=U ((s-2)%5):=by
  simp only [phase,mod,dec,nth0,U,PCMRecordHeadStep.predWord_unary]
  rw [modConst_exact _ _ (by decide)]
  simp [U]; omega
theorem state_exact (s a w v j:Nat):state j (input s a w v)=U (PCMPolynomialClock.state ((s-2)/5) j):=by
  rw [state,plus,times_U,stage_exact]
  simp only [num,U,List.length_replicate,←List.replicate_add,PCMPolynomialClock.state]
  congr 1;omega
theorem test_exact (f:WF)(z:Word)(n k:Nat)(hf:f z=U n):
    eq f (num k) z=decide (n=k):=by
  simp only [eq,PCMRecordHeadStep.eqW,eqPair,left_pair,right_pair,hf,num]
  exact CanonicalClockNative.unary_eq _ _
theorem even_exact (s a w v:Nat):even (input s a w v)=decide ((s-2)/5%2=0):=by
  apply test_exact
  rw [mod,stage_exact,modConst_exact _ _ (by decide)]
  simp [U]

theorem branch_exact (s a w v p W V:Nat)(f g:WF)
    (hf:f (input s a w v)=U W)(hg:g (input s a w v)=U V):
    branch p f g (input s a w v)=actWord (PCMPolynomialClock.phaseAction ((s-2)/5) p a W V):=by
  let z:=input s a w v
  have hA:nth 1 z=U a:=nth1 ..
  have hS(j:Nat):state j z=U (PCMPolynomialClock.state ((s-2)/5) j):=state_exact ..
  change f z=U W at hf
  change g z=U V at hg
  change branch p f g z=_
  unfold branch PCMPolynomialClock.phaseAction
  by_cases hp0:p=0
  · simp [hp0,if_true,sel,test_exact f z W 1 hf,test_exact (nth 1) z a 3 hA]
    by_cases hW:W=1
    · simp [hW,decide_true,if_true,mk,packFields,List.map_cons,List.map_nil,hS,num,hf,actWord]
    · by_cases hA3:a=3 <;> simp [sel,test_exact (nth 1) z a 3 hA,hW,hA3,decide_false,decide_true,if_true,if_false,
        mk,packFields,List.map_cons,List.map_nil,hS,num,hf,hg,actWord]
  · by_cases hp1:p=1
    · by_cases hW:W=2 <;> simp [hp0,hp1,if_false,if_true,sel,test_exact f z W 2 hf,
        hW,decide_true,decide_false,mk,packFields,List.map_cons,List.map_nil,hS,num,hf,hg,actWord]
    · by_cases hp2:p=2
      · by_cases hW:W=2 <;> simp [hp0,hp1,hp2,if_false,if_true,sel,test_exact f z W 2 hf,
          hW,decide_true,decide_false,mk,packFields,List.map_cons,List.map_nil,hS,num,hf,hg,actWord]
      · by_cases hp3:p=3
        · by_cases hV:V=2 <;> simp [hp0,hp1,hp2,hp3,if_false,if_true,sel,test_exact g z V 2 hg,
            hV,decide_true,decide_false,mk,packFields,List.map_cons,List.map_nil,hS,num,hf,hg,actWord]
        · have hLast:PCMPolynomialClock.state ((s-2)/5) 5=PCMPolynomialClock.state ((s-2)/5+1) 0:=by
            unfold PCMPolynomialClock.state;omega
          by_cases hA0:a=0 <;> simp [hp0,hp1,hp2,hp3,if_false,if_true,sel,test_exact (nth 1) z a 0 hA,
            hA0,decide_true,decide_false,mk,packFields,List.map_cons,List.map_nil,hS,num,hf,hg,actWord,hLast]

theorem phaseRecord_exact (s a w v W V:Nat)(f g:WF)
    (hf:f (input s a w v)=U W)(hg:g (input s a w v)=U V):
    phaseRecord f g (input s a w v)=actWord (PCMPolynomialClock.phaseAction ((s-2)/5) ((s-2)%5) a W V):=by
  let z:=input s a w v
  have hP:phase z=U ((s-2)%5):=phase_exact ..
  have hB (j:Nat):branch j f g z=actWord (PCMPolynomialClock.phaseAction ((s-2)/5) j a W V):=branch_exact _ _ _ _ _ _ _ _ _ hf hg
  change phaseRecord f g z=_
  unfold phaseRecord sel
  have he:((s-2)%5)=0∨((s-2)%5)=1∨((s-2)%5)=2∨((s-2)%5)=3∨((s-2)%5)=4:=by omega
  rcases he with h|h|h|h|h <;> simp [test_exact phase z _ _ hP,h,decide_true,decide_false,if_true,if_false,hB]

theorem swapRecord_exact (r:PCMDecisionTwin.Action):swapRecord (actWord r)=actWord (PCMPolynomialClock.swap r):=by
  let z:=actWord r
  have h0:nth 0 z=U r.dest:=nth_encode _ _ (by simp [z,actWord])
  have h1:nth 1 z=U r.inputMove:=nth_encode _ _ (by simp [z,actWord])
  have h2:nth 2 z=U r.write:=nth_encode _ _ (by simp [z,actWord])
  have h3:nth 3 z=U r.workMove:=nth_encode _ _ (by simp [z,actWord])
  have h4:nth 4 z=U r.write2:=nth_encode _ _ (by simp [z,actWord])
  have h5:nth 5 z=U r.workMove2:=nth_encode _ _ (by simp [z,actWord])
  change swapRecord z=_
  simp only [swapRecord,packFields,List.map_cons,List.map_nil,h0,h1,h2,h3,h4,h5,actWord,PCMPolynomialClock.swap]

theorem action_exact (s a w v:Nat):action (input s a w v)=actWord (PCMPolynomialClock.action s a w v):=by
  let z:=input s a w v
  have h0:nth 0 z=U s:=nth0 ..
  have hV:nth 3 z=U v:=nth3 ..
  have hE:even z=decide ((s-2)/5%2=0):=even_exact ..
  have hP:phaseRecord (nth 2) (nth 3) z=actWord (PCMPolynomialClock.phaseAction ((s-2)/5) ((s-2)%5) a w v):=
    phaseRecord_exact _ _ _ _ _ _ _ _ (nth2 ..) (nth3 ..)
  have hS:phaseRecord (nth 3) (nth 2) z=actWord (PCMPolynomialClock.phaseAction ((s-2)/5) ((s-2)%5) a v w):=
    phaseRecord_exact _ _ _ _ _ _ _ _ (nth3 ..) (nth2 ..)
  change action z=_
  unfold action PCMPolynomialClock.action sel
  by_cases hs:s=0
  · rw [if_pos hs]
    simp [hs,test_exact (nth 0) z s 0 h0,mk,packFields,num,actWord]
  · rw [if_neg hs]
    by_cases hs1:s=1
    · rw [if_pos hs1]
      simp [hs,hs1,test_exact (nth 0) z s 0 h0,test_exact (nth 0) z s 1 h0,mk,packFields,num,hV,actWord]
    · rw [if_neg hs1]
      simp only [test_exact (nth 0) z s 0 h0,test_exact (nth 0) z s 1 h0,hs,hs1,decide_false,
        Bool.false_eq_true,if_false,hE]
      by_cases he:(s-2)/5%2=0
      · simp [he,hP]
      · simp [he,hS,swapRecord_exact]

#print axioms action_rep
#print axioms branch_rep
#print axioms phaseRecord_rep
#print axioms stage_exact
#print axioms phase_exact
#print axioms state_exact
#print axioms test_exact
#print axioms even_exact
#print axioms branch_exact
#print axioms phaseRecord_exact
#print axioms swapRecord_exact
#print axioms action_exact
end ATG.PaperII.ControllerPolynomialClockRows
