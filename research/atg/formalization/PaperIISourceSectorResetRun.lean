import PaperIISourceSectorReset
set_option maxHeartbeats 2000000
namespace ATG.PaperII.SourceSectorResetRun
open PaperI.Native PCMDecisionCounter PCMVirtualSector SourceSectorReset
open PCMClockSplice (Good read_good set_good)
open PCMCutoff (iter iter_add)
structure At (P:Spec) (o:Nat) (c:Bool) : Prop where
  room:o+6≤P.q
  rules:∀ s a w,s<6→a<4→w<3→P.action (o+s) a w=shifted o (SourceSectorReset.action c s a w)
theorem own_at (c:Bool) : At (SourceSectorReset.spec c) 0 c := by
  refine ⟨by simp [SourceSectorReset.spec],?_⟩
  intro s a w hs ha hw
  simp [SourceSectorReset.spec,shifted]
theorem phase_step (P:Spec) (o:Nat) (c:Bool) (R:At P o c)
    (F:Word) (T s x k:Nat) (A:List Nat) (hs:s<6) (hx:x≤F.length+1) (hA:Good A) :
    step .decision (some (code P)) F (cfg T (o+s) x k A)=
      let r:=SourceSectorReset.action c s (inputSymbol F x) (A.getD k 0)
      cfg T (o+r.dest) x (moveHead k r.workMove) (A.set k r.write) := by
  have hw:=read_good A k hA
  rw [step_live _ _ _ _ _ _ _ (by have:=R.room;omega) hw,R.rules _ _ _ hs (inputSymbol_bound _ _) hw]
  have hi:(SourceSectorReset.action c s (inputSymbol F x) (A.getD k 0)).inputMove=1 := by
    unfold SourceSectorReset.action
    split <;> (first | rfl | split) <;> (first | rfl | split) <;> (first | rfl | split) <;> (first | rfl | split) <;> rfl
  simp only [shifted,hi,moveInput,moveHead,Nat.add_sub_cancel,Nat.min_eq_right hx]
theorem start_pass (P:Spec) (o:Nat) (c:Bool) (R:At P o c)
    (F:Word) (T x b:Nat) (A:List Nat) (hx:x≤F.length+1) (hA:Good A) :
    iter (step .decision (some (code P)) F) (cfg T o x b A) 2=
      cfg T (o+2) x (flag b 0) A := by
  have h0:=phase_step P o c R F T 0 x b A (by decide) hx hA
  have h1:=phase_step P o c R F T 1 x (b+1) A (by decide) hx hA
  simp [SourceSectorReset.action,moveHead,PCMRight.set_same] at h0 h1
  simp only [iter]
  rw [h0,h1]; rfl

theorem pair_step (P:Spec) (o:Nat) (c:Bool) (R:At P o c)
    (F:Word) (T x b L h j:Nat) (A:List Nat) (D:Nat→Nat)
    (H:Sector A b L h D) (hx:x≤F.length+1) (hj:j≤L) :
    iter (step .decision (some (code P)) F)
      (cfg T (o+(if j=0 then 2 else 4)) x (flag b j) (pass c A b j)) 2 =
      cfg T (o+4) x (flag b (j+1)) (pass c A b (j+1)) := by
  let B:=pass c A b j
  let C:=B.set (flag b j) (if j=0 then 1 else 0)
  have hg:Good B:=pass_good _ _ _ _ H.good
  have hc:Good C:=set_good _ _ _ hg (by split <;> decide)
  have hf:B.getD (flag b j) 0=A.getD (flag b j) 0 :=
    pass_untouched _ _ _ _ _ (by intro k hk;exact ⟨distinct_flags _ _ _ (by omega),Ne.symm (distinct_cell_flag _ _ _)⟩)
  have hd:C.getD (cell b j) 0=B.getD (cell b j) 0 :=
    setD_ne _ _ _ _ (Ne.symm (distinct_cell_flag _ _ _))
  have hw:B.getD (flag b j) 0≠2:=by rw [hf,H.flags j hj];split <;> decide
  have hn:(if j=0 then 2 else 4)<6:=by split <;> decide
  have hn':(if j=0 then 3 else 5)<6:=by split <;> decide
  have h0:=phase_step P o c R F T _ x (flag b j) B hn hx hg
  have h1:=phase_step P o c R F T _ x (cell b j) C hn' hx hc
  have hp:flag b j+1=cell b j:=by rfl
  have hp':cell b j+1=flag b (j+1):=by unfold cell flag;omega
  have h0' : step .decision (some (code P)) F
      (cfg T (o+(if j=0 then 2 else 4)) x (flag b j) B)=
      cfg T (o+(if j=0 then 3 else 5)) x (cell b j) C := by
    by_cases hz:j=0
    · simpa only [if_pos hz,SourceSectorReset.action,show ¬(2:Nat)=0 by decide,
        show ¬(2:Nat)=1 by decide,if_false,if_true,moveHead,Nat.add_sub_cancel,
        hp,C] using h0
    · simpa only [if_neg hz,SourceSectorReset.action,show ¬(4:Nat)=0 by decide,
        show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=2 by decide,
        show ¬((4:Nat)=3∨4=5) by decide,if_false,if_neg hw,moveHead,Nat.add_sub_cancel,
        hp,C] using h0
  have h1' : step .decision (some (code P)) F
      (cfg T (o+(if j=0 then 3 else 5)) x (cell b j) C)=
      cfg T (o+4) x (flag b (j+1)) (pass c A b (j+1)) := by
    by_cases hz:j=0
    · simpa only [if_pos hz,SourceSectorReset.action,show ¬(3:Nat)=0 by decide,
        show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,
        show ((3:Nat)=3∨3=5) by decide,if_false,if_true,true_or,or_true,moveHead,Nat.add_sub_cancel,
        hp',hd,pass,B,C,setD_ne _ _ _ _ (Ne.symm (distinct_cell_flag b j j))] using h1
    · simpa only [if_neg hz,SourceSectorReset.action,show ¬(5:Nat)=0 by decide,
        show ¬(5:Nat)=1 by decide,show ¬(5:Nat)=2 by decide,
        show ((5:Nat)=3∨5=5) by decide,if_false,if_true,true_or,or_true,moveHead,Nat.add_sub_cancel,
        hp',hd,pass,B,C,setD_ne _ _ _ _ (Ne.symm (distinct_cell_flag b j j))] using h1
  change step .decision (some (code P)) F (step .decision (some (code P)) F
      (cfg T (o+(if j=0 then 2 else 4)) x (flag b j) B))=_
  rw [h0',h1']

theorem pairs (P:Spec) (o:Nat) (c:Bool) (R:At P o c)
    (F:Word) (T x b L h n:Nat) (A:List Nat) (D:Nat→Nat)
    (H:Sector A b L h D) (hx:x≤F.length+1) (hn:n≤L+1) :
    iter (step .decision (some (code P)) F) (cfg T (o+2) x (flag b 0) A) (2*n)=
      cfg T (o+(if n=0 then 2 else 4)) x (flag b n) (pass c A b n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [show 2*(n+1)=2*n+2 by omega,iter_add,ih (by omega)]
    simpa using pair_step P o c R F T x b L h n A D H hx (by omega)

theorem sector_run (P:Spec) (o:Nat) (c:Bool) (R:At P o c)
    (F:Word) (T x b L h:Nat) (A:List Nat) (D:Nat→Nat)
    (H:Sector A b L h D) (hx:x≤F.length+1) :
    iter (step .decision (some (code P)) F) (cfg T o x b A) (2*L+5)=
      cfg T (o+6) x (stop b L) (pass c A b (L+1)) := by
  let B:=pass c A b (L+1)
  have h0:=start_pass P o c R F T x b A hx H.good
  have h1:=pairs P o c R F T x b L h (L+1) A D H hx (by omega)
  have hs:=pass_sector c A b L h D H
  have h2:=phase_step P o c R F T 4 x (stop b L) B (by decide) hx hs.good
  have hr:B.getD (stop b L) 0=2:=hs.right
  rw [hr] at h2
  simp [SourceSectorReset.action,moveHead] at h2
  have hkeep:B.set (stop b L) 2=B := by rw [←hr,PCMRight.set_same]
  rw [hkeep] at h2
  rw [show 2*L+5=(2+2*(L+1))+1 by omega,iter,iter_add,h0]
  simpa [stop,B] using (show step .decision (some (code P)) F
      (iter (step .decision (some (code P)) F) (cfg T (o+2) x (flag b 0) A) (2*(L+1)))=_
    from by rw [h1];simpa [stop,B] using h2)
#print axioms own_at
#print axioms phase_step
#print axioms start_pass
#print axioms pair_step
#print axioms pairs
#print axioms sector_run
end ATG.PaperII.SourceSectorResetRun
