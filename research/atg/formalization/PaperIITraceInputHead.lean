import PaperIITraceSectorLayout
/-! Native one-hot emission of the genuine physical input head, without
losing its location. Scratch is the untouched region immediately beyond
a packed boundary. The controller moves its physical heads together,
uses the true boundary trit to restore the original input head, and
never writes scratch or any source cells. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TraceInputHead
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)
open PCMSearchPhase (run)
structure Scratch (A:List Nat) (b N:Nat):Prop where
  boundary:A.getD b 0=2
  tail:∀ j,1≤j→j≤N→A.getD (b+j) 0≠2
  good:Good A

def action (s a w v:Nat):Action:=
  if s=0 then
    if a=0 then ⟨1,1,w,1,v,1,2⟩ else ⟨0,0,w,2,v,1,1⟩
  else if s=1 then
    if w=2 then ⟨2,1,w,1,v,1,0⟩ else ⟨1,2,w,0,v,1,0⟩
  else if s=2 then
    if a=3 then ⟨3,1,w,1,v,1,0⟩ else ⟨2,2,w,2,v,1,1⟩
  else if w=2 then ⟨4,1,w,1,v,1,0⟩ else ⟨3,0,w,0,v,1,0⟩
def spec:Spec where
  q:=4
  action:=action
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split <;> (try split) <;> (try split) <;> (try split) <;> simp [hw,hv]

theorem tick (X:Word) (T s h k l:Nat) (A B:List Nat) (out:Word)
    (hs:s<4) (gA:Good A) (gB:Good B) :
    step .search (some (code spec)) X (cfg T s h k l A B out)=
      let r:=action s (inputSymbol X h) (A.getD k 0) (B.getD l 0)
      cfg T r.dest (moveInput X.length h r.inputMove) (moveHead k r.workMove) l A B
        (out++appendAction .search r.out) := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  let r:=action s (inputSymbol X h) (A.getD k 0) (B.getD l 0)
  have hr:r.write=A.getD k 0∧r.write2=B.getD l 0∧r.workMove2=1:=by
    dsimp [r,action]
    split <;> (try split) <;> (try split) <;> (try split) <;> simp
  obtain ⟨hw,hv,hm⟩:=hr
  change cfg T r.dest (moveInput X.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
    (A.set k r.write) (B.set l r.write2) (out++appendAction .search r.out)=_
  rw [hw,hv,hm,PCMRight.set_same,PCMRight.set_same]
  simp [moveHead,r]

theorem nonzero_symbol (X:Word) (h:Nat) (hh:0<h):inputSymbol X h≠0:=by
  simp [inputSymbol,show h≠0 by omega];split <;> omega
theorem not_right (X:Word) (h:Nat) (hh:h≤X.length):inputSymbol X h≠3:=by
  by_cases he:h=0
  · simp [inputSymbol,he]
  · simp [inputSymbol,he,hh,bitNat];split <;> decide

theorem false_tail (n:Nat):List.replicate (n+1) false=List.replicate n false++[false]:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change false::List.replicate (n+1) false=false::(List.replicate n false++[false]);rw [ih]

theorem leftRun (X:Word) (T h b l n:Nat) (A B:List Nat) (out:Word)
    (hh:h≤X.length+1) (hn:n≤h) (gA:Good A) (gB:Good B):
    run spec X (cfg T 0 h b l A B out) n=
      cfg T 0 (h-n) (b+n) l A B (out++List.replicate n false) := by
  induction n with
  | zero=>simp [run,iter]
  | succ n ih=>
    change step .search (some (code spec)) X (run spec X (cfg T 0 h b l A B out) n)=_
    rw [ih (by omega),tick _ _ _ _ _ _ _ _ _ (by decide) gA gB]
    have hne:=nonzero_symbol X (h-n) (by omega)
    simp [action,hne,moveInput,moveHead,Nat.min_eq_right (show h-n-1≤X.length+1 by omega),
      appendAction,false_tail n,List.append_assoc]
    congr 1 <;> omega

theorem restoreRun (X:Word) (T h b l j:Nat) (A B:List Nat) (out:Word)
    (hs:Scratch A b (X.length+1)) (gB:Good B) (hh:h≤X.length+1) (hj:j≤h):
    run spec X (cfg T 1 0 (b+h) l A B out) j=
      cfg T 1 j (b+(h-j)) l A B out := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change step .search (some (code spec)) X (run spec X (cfg T 1 0 (b+h) l A B out) j)=_
    rw [ih (by omega),tick _ _ _ _ _ _ _ _ _ (by decide) hs.good gB]
    have hne:=hs.tail (h-j) (by omega) (by omega)
    simp only [action,show ¬(1:Nat)=0 by decide,if_false,if_true,if_neg hne,moveInput,moveHead,
      Nat.min_eq_right (show j+2-1≤X.length+1 by omega),appendAction,List.append_nil]
    congr 1 <;> omega

theorem rightRun (X:Word) (T h b l j:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B) (hh:h≤X.length+1) (hj:h+j≤X.length+1):
    run spec X (cfg T 2 h b l A B out) j=
      cfg T 2 (h+j) (b+j) l A B (out++List.replicate j false) := by
  induction j with
  | zero=>simp [run,iter]
  | succ j ih=>
    change step .search (some (code spec)) X (run spec X (cfg T 2 h b l A B out) j)=_
    rw [ih (by omega),tick _ _ _ _ _ _ _ _ _ (by decide) gA gB]
    have hne:=not_right X (h+j) (by omega)
    simp [action,hne,moveInput,moveHead,Nat.min_eq_right (show h+j+1≤X.length+1 by omega),
      appendAction,false_tail j,List.append_assoc]
    congr 1 <;> omega

theorem returnRun (X:Word) (T h b l j:Nat) (A B:List Nat) (out:Word)
    (hs:Scratch A b (X.length+1)) (gB:Good B) (hh:h≤X.length+1) (hj:j≤X.length+1-h):
    run spec X (cfg T 3 (X.length+1) (b+(X.length+1-h)) l A B out) j=
      cfg T 3 (X.length+1-j) (b+(X.length+1-h-j)) l A B out := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change step .search (some (code spec)) X
      (run spec X (cfg T 3 (X.length+1) (b+(X.length+1-h)) l A B out) j)=_
    rw [ih (by omega),tick _ _ _ _ _ _ _ _ _ (by decide) hs.good gB]
    have hne:=hs.tail (X.length+1-h-j) (by omega) (by omega)
    simp only [action,show ¬(3:Nat)=0 by decide,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,if_false,if_neg hne]
    simp [moveInput,moveHead,Nat.min_eq_right (show X.length+1-j-1≤X.length+1 by omega),appendAction]
    congr 1 <;> omega

theorem emit_head (X:Word) (T h b l:Nat) (A B:List Nat) (out:Word)
    (hs:Scratch A b (X.length+1)) (gB:Good B) (hh:h≤X.length+1):
    run spec X (cfg T 0 h b l A B out) (2*(X.length+1)+4)=
      cfg T spec.q h b l A B (out++oneHot (X.length+2) h) := by
  let k:=X.length+1-h
  let o1:=out++List.replicate h false
  let o2:=o1++[true]
  let o3:=o2++List.replicate k false
  let f:=step .search (some (code spec)) X
  have a0:=leftRun X T h b l h A B out hh (by omega) hs.good gB
  have a:iter f (cfg T 0 h b l A B out) h=cfg T 0 0 (b+h) l A B o1:=by
    simpa [f,o1] using a0
  have b1:=tick X T 0 0 (b+h) l A B o1 (by decide) hs.good gB
  have b':f (cfg T 0 0 (b+h) l A B o1)=cfg T 1 0 (b+h) l A B o2:=by
    simpa [f,action,inputSymbol,moveInput,moveHead,appendAction,o2] using b1
  have c:=restoreRun X T h b l h A B o2 hs gB hh (by omega)
  have c':iter f (cfg T 1 0 (b+h) l A B o2) h=cfg T 1 h b l A B o2:=by simpa [f] using c
  have d:=tick X T 1 h b l A B o2 (by decide) hs.good gB
  rw [hs.boundary] at d
  have d':f (cfg T 1 h b l A B o2)=cfg T 2 h b l A B o2:=by simpa [f,action,moveInput,moveHead,hh,appendAction] using d
  have e:=rightRun X T h b l k A B o2 hs.good gB hh (by dsimp [k];omega)
  have e':iter f (cfg T 2 h b l A B o2) k=cfg T 2 (X.length+1) (b+k) l A B o3:=by
    have hk:h+k=X.length+1:=by dsimp [k];omega
    simpa [f,hk,o3] using e
  have g:=tick X T 2 (X.length+1) (b+k) l A B o3 (by decide) hs.good gB
  have g':f (cfg T 2 (X.length+1) (b+k) l A B o3)=cfg T 3 (X.length+1) (b+k) l A B o3:=by
    simpa [f,action,inputSymbol,moveInput,moveHead,appendAction] using g
  have i:=returnRun X T h b l k A B o3 hs gB hh (by dsimp [k];omega)
  have i':iter f (cfg T 3 (X.length+1) (b+k) l A B o3) k=cfg T 3 h b l A B o3:=by
    have hk:X.length+1-k=h:=by dsimp [k];omega
    simpa [f,k,hk] using i
  have j:=tick X T 3 h b l A B o3 (by decide) hs.good gB
  rw [hs.boundary] at j
  have j':f (cfg T 3 h b l A B o3)=cfg T spec.q h b l A B o3:=by
    simpa [f,action,spec,moveInput,moveHead,hh,appendAction] using j
  have hHot:oneHot (X.length+2) h=List.replicate h false++[true]++List.replicate k false:=by
    have he:oneHot (X.length+2) h=ClockRecord.oneHot (X.length+1) h:=by
      simp [oneHot,ClockRecord.oneHot]
      intro a ha
      by_cases he:a=h <;> simp [he]
    rw [he,ProducerClockFields.oneHot_split _ _ hh]
  change iter f _ _=_
  rw [show 2*(X.length+1)+4=h+1+h+1+k+1+k+1 by dsimp [k];omega,
    iter,iter_add,iter,iter_add,iter,iter_add,iter,a,b',c',d',e',g',i',j',hHot]
  simp [o1,o2,o3,List.append_assoc]
#print axioms tick
#print axioms nonzero_symbol
#print axioms not_right
#print axioms false_tail
#print axioms leftRun
#print axioms restoreRun
#print axioms rightRun
#print axioms returnRun
#print axioms emit_head
end ATG.PaperII.TraceInputHead
