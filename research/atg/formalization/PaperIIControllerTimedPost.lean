import PaperIIControllerTimedDispatch
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerTimedNative
open PaperI.Native PCMKernelClosure
open ControllerRepOn PCMSourceSimulator PCMVirtualSector
noncomputable section

variable {D:Input→ Prop}

def writeValue (x:Input):Nat:=(writes x.P (rowN x)).w (writeI x)
def writeDir (x:Input):Nat:=(writes x.P (rowN x)).dir (writeI x)
theorem n_writeValue (hLive:∀ x,D x→ live x)(hP:∀ x,D x→ rowP x<110):N D writeValue:=by
  have hR:∀ x,D x→ rowN x<972*x.P.q:=fun x hx=>rowN_bound x (hLive x hx)
  have hI:∀ x,D x→ writeI x<5:=fun x hx=>writeI_bound x (hP x hx)
  refine nr_congr (n_sourceAct n_rowN n_writeI hR (fun x hx=>(hI x hx).trans (by decide))) ?_
  intro x hx
  have hr:=hR x hx;have hi:=hI x hx
  have hEq:writeI x=0∨writeI x=1∨writeI x=2∨writeI x=3∨writeI x=4:=by omega
  have he:=rowAt_fields x.P (rowN x)
  change rowAt x.P (rowN x)=_ at he
  unfold writeValue writes
  simp only [hr,if_true]
  rw [he]
  rcases hEq with h|h|h|h|h <;> simp [h]
theorem n_writeDir (hLive:∀ x,D x→ live x)(hP:∀ x,D x→ rowP x<110):N D writeDir:=by
  have hR:∀ x,D x→ rowN x<972*x.P.q:=fun x hx=>rowN_bound x (hLive x hx)
  have hI:∀ x,D x→ writeI x<5:=fun x hx=>writeI_bound x (hP x hx)
  refine nr_congr (n_sourceAct n_rowN (nr_add (nr_const 6) n_writeI) hR (fun x hx=>by have h:=hI x hx;omega)) ?_
  intro x hx
  have hr:=hR x hx;have hi:=hI x hx
  have hEq:writeI x=0∨writeI x=1∨writeI x=2∨writeI x=3∨writeI x=4:=by omega
  have he:=rowAt_fields x.P (rowN x)
  change rowAt x.P (rowN x)=_ at he
  unfold writeDir writes
  simp only [hr,if_true]
  rw [he]
  rcases hEq with h|h|h|h|h <;> simp [h]

theorem write_counter (hLive:∀ x,D x→ live x)(hP:∀ x,D x→ rowP x<110):
    CounterOn D (fun x=>shifted (rowO x+20) (PCMFiveWrites.action (writes x.P (rowN x)) (writeP x) (inp x) (work x))) :=by
  let p:=fun x:Input=>writePhase x=15
  let f:Input→A:=fun x=>⟨rowO x+20+18*(writeI x+1),1,work x,1⟩
  let g:=fun x:Input=>shifted (rowO x+20+18*writeI x) (writer (writeValue x) (writeDir x) (writePhase x) (work x))
  have hp:B D (fun x=>decide (p x)):=nr_eq n_writePhase (nr_const 15)
  have hf:CounterOn (fun x=>D x∧p x) f:=counter_fields
    (nr_add (nr_add n_rowO (nr_const 20)) (nr_mul (nr_const 18) (nr_add n_writeI (nr_const 1))))
    (nr_const 1) n_work (nr_const 1)
  have hU:N D writeValue:=n_writeValue hLive hP
  have hV:N D writeDir:=n_writeDir hLive hP
  have hg:CounterOn (fun x=>D x∧¬p x) g:=counter_shift
    (writer_on (nr_mono hU (fun x hx=>hx.1)) (nr_mono hV (fun x hx=>hx.1)) n_writePhase
      (fun x hx=>((writes x.P (rowN x)).legal _ (writeI_bound x (hP x hx.1))).1)
      (fun x hx=>((writes x.P (rowN x)).legal _ (writeI_bound x (hP x hx.1))).2)
      (fun x hx=>Nat.mod_lt _ (by decide)))
    (nr_add (nr_add n_rowO (nr_const 20)) (nr_mul (nr_const 18) n_writeI))
  refine counter_congr (counter_if hp hf hg) (fun x hx=>?_ )
  change (if p x then f x else g x)=_
  unfold PCMFiveWrites.action
  change _=shifted (rowO x+20) (if writePhase x=15 then _ else _)
  by_cases h:p x
  · have h':writePhase x=15:=h
    simp [h,h',f,shifted,PCMFiveWrites.base,writeI,Nat.add_assoc]
  · have h':writeP x % 18≠15:=h
    simp [h,h',g,shifted,PCMFiveWrites.base,writeI,writePhase,writeValue,writeDir,Nat.add_assoc]

def commitSource (x:Input):Nat:=(rowAt x.P (rowN x)).dest
def commitTarget (x:Input):Nat:=dest x.P (commitSource x)
theorem n_commitSource (hLive:∀ x,D x→ live x):N D commitSource:=
  n_sourceDest n_rowN (fun x hx=>rowN_bound x (hLive x hx))
theorem n_commitTarget (hLive:∀ x,D x→ live x):N D commitTarget:=by
  have hs:N D commitSource:=n_commitSource hLive
  let p:=fun x:Input=>commitSource x<x.P.q
  let p2:=fun x:Input=>commitSource x=x.P.q
  have h1:B D (fun x=>decide (p x)):=nr_lt hs n_q
  have h2:B (fun x=>D x∧¬p x) (fun x=>decide (p2 x)):=nr_eq (nr_mono hs (fun x hx=>hx.1)) n_q
  exact nr_if h1 (nr_mul (nr_const readWidth) (nr_mono hs (fun x hx=>hx.1)))
    (nr_if h2 n_total (nr_add n_total (nr_const 1)))

theorem commit_counter (hLive:∀ x,D x→ live x):
    CounterOn D (fun x=>⟨dest x.P (sourceRow x.P (rowN x)).dest,(sourceRow x.P (rowN x)).inputMove,work x,1⟩):=by
  have hR:∀ x,D x→ rowN x<972*x.P.q:=fun x hx=>rowN_bound x (hLive x hx)
  refine counter_congr (counter_fields (n_commitTarget hLive)
    (n_sourceAct n_rowN (nr_const 5) hR (fun _ _=>by decide)) n_work (nr_const 1)) ?_
  intro x hx
  unfold commitTarget commitSource
  rw [rowAt_fields]
  rfl

theorem post_counter (hLive:∀ x,D x→ live x)(hPost:∀ x,D x→ lim x≤state x):
    CounterOn D (fun x=>PCMSourceSimulator.action x.P (state x) (inp x) (work x)):=by
  let p:=fun x:Input=>rowP x<20
  let p2:=fun x:Input=>rowP x<110
  let p3:=fun x:Input=>rowP x<130
  let f:=fun x:Input=>shifted (rowO x) (PCMLinkPasses.backAction (rowP x) (work x))
  let g:=fun x:Input=>shifted (rowO x+20) (PCMFiveWrites.action (writes x.P (rowN x)) (writeP x) (inp x) (work x))
  let h:=fun x:Input=>shifted (rowO x+110) (PCMLinkPasses.backAction (rowP x-110) (work x))
  let k:Input→A:=fun x=>⟨dest x.P (sourceRow x.P (rowN x)).dest,(sourceRow x.P (rowN x)).inputMove,work x,1⟩
  have hp:B D (fun x=>decide (p x)):=nr_lt n_rowP (nr_const 20)
  have hp2:B (fun x=>D x∧¬p x) (fun x=>decide (p2 x)):=nr_lt n_rowP (nr_const 110)
  have hp3:B (fun x=>(D x∧¬p x)∧¬p2 x) (fun x=>decide (p3 x)):=nr_lt n_rowP (nr_const 130)
  have hf:CounterOn (fun x=>D x∧p x) f:=counter_shift (back_on n_rowP (fun x hx=>hx.2)) n_rowO
  have hg:CounterOn (fun x=>(D x∧¬p x)∧p2 x) g:=write_counter (fun x hx=>hLive x hx.1.1) (fun x hx=>hx.2)
  have hh:CounterOn (fun x=>((D x∧¬p x)∧¬p2 x)∧p3 x) h:=counter_shift
    (back_on (nr_sub n_rowP (nr_const 110)) (fun x hx=>by have h:=hx.2;change rowP x<130 at h;omega))
    (nr_add n_rowO (nr_const 110))
  have hk:CounterOn (fun x=>((D x∧¬p x)∧¬p2 x)∧¬p3 x) k:=commit_counter (fun x hx=>hLive x hx.1.1.1)
  refine counter_congr (counter_if hp hf (counter_if hp2 hg (counter_if hp3 hh hk))) (fun x hx=>?_ )
  have hP:=hPost x hx
  change limit x.P≤state x at hP
  unfold PCMSourceSimulator.action
  rw [if_neg (by omega:¬state x<limit x.P)]
  rfl

theorem source_counter (hLive:∀ x,D x→ live x):
    CounterOn D (fun x=>PCMSourceSimulator.action x.P (state x) (inp x) (work x)):=by
  let p:=fun x:Input=>state x<lim x
  have hp:B D (fun x=>decide (p x)):=nr_lt n_state n_lim
  have h1:CounterOn (fun x=>D x∧p x) (fun x=>PCMSourceSimulator.action x.P (state x) (inp x) (work x)):=
    read_counter (fun x hx=>hx.2)
  have h2:CounterOn (fun x=>D x∧¬p x) (fun x=>PCMSourceSimulator.action x.P (state x) (inp x) (work x)):=
    post_counter (fun x hx=>hLive x hx.1) (fun x hx=>by have h:=hx.2;dsimp [p] at h;omega)
  exact counter_congr (counter_if hp h1 h2) (fun x hx=>by simp)

#print axioms n_writeValue
#print axioms n_writeDir
#print axioms write_counter
#print axioms n_commitSource
#print axioms n_commitTarget
#print axioms commit_counter
#print axioms post_counter
#print axioms source_counter
end
end ATG.PaperII.ControllerTimedNative
