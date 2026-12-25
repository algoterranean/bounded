import PaperIIPCMDecisionFull

/-! Reserve two actual tapes for the polynomial timer; remaining
three physical work tapes simulate the fixed source exactly. Source
descriptors in this fragment use at most three work tapes. This is
not the unrestricted five-source-tape compiler. -/
namespace ATG.PaperII.PCMClockSplice
open PaperI.Native PCMDecisionFull PCMEnum PCMClocked PCMKernelClosure
open PCMCutoff (iter iter_add)
open PCMRight (tape tape_read)
open PCMPolynomialClock (state oriented elapsed runStep)

structure Source where
  q : Nat
  action : Nat → Nat → Nat → Nat → Nat → Action
  pos : 0<q
  legal : ∀ s a w v x, s<q → a<4 → w<3 → v<3 → x<3 →
    let r := action s a w v x
    r.dest≤q+1 ∧ r.inputMove<3 ∧ r.write1<3 ∧ r.move1<3 ∧
      r.write2<3 ∧ r.move2<3 ∧ r.write3<3 ∧ r.move3<3

def source (P : Source) : PCMDecisionFull.Spec where
  q := P.q
  action s a w v x _ _ :=
    let r:=P.action s a w v x
    ⟨r.dest,r.inputMove,r.write1,r.move1,r.write2,r.move2,r.write3,r.move3,0,1,0,1⟩
  pos := P.pos
  legal := by
    intro s a w v x y z hs ha hw hv hx hy hz
    obtain ⟨hd,hi,h1,h2,h3,h4,h5,h6⟩:=P.legal s a w v x hs ha hw hv hx
    exact ⟨hd,hi,h1,h2,h3,h4,h5,h6,by simp,by simp,by simp,by simp⟩

def action (P : Source) (d s a w v x y z : Nat) : Action :=
  if s<state d 0 then
    let r:=PCMPolynomialClock.action s a w v
    ⟨r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,x,1,y,1,z,1⟩
  else
    let k:=s-state d 0
    let c:=if d%2=0 then w else v
    if c=0 then
      ⟨state d 0+P.q+2+(if k=P.q then 0 else 1),1,w,1,v,1,x,1,y,1,z,1⟩
    else if k<P.q then
      let r:=P.action k a x y z
      ⟨state d 0+r.dest,r.inputMove,w,(if d%2=0 then 2 else 1),v,(if d%2=0 then 1 else 2),
        r.write1,r.move1,r.write2,r.move2,r.write3,r.move3⟩
    else
      ⟨s,1,w,(if d%2=0 then 2 else 1),v,(if d%2=0 then 1 else 2),x,1,y,1,z,1⟩

def spec (P : Source) (d : Nat) : PCMDecisionFull.Spec where
  q := state d 0+P.q+2
  action := action P d
  pos := by omega
  legal := by
    intro s a w v x y z hs ha hw hv hx hy hz
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,h1,h2,h3,h4⟩:=(PCMPolynomialClock.spec d).legal s a w v h ha hw hv
      change (PCMPolynomialClock.action s a w v).dest≤state d 0+1 at hd
      simp [PCMPolynomialClock.spec] at hi h1 h2 h3 h4
      simp [hi,h1,h2,h3,h4,hx,hy,hz]; omega
    · dsimp
      by_cases hpar : d%2=0
      · simp only [if_pos hpar]
        by_cases hc : w=0
        · simp only [if_pos hc]
          split <;> simp [hw,hv,hx,hy,hz]
        · simp only [if_neg hc]
          by_cases hk : s-state d 0<P.q
          · obtain ⟨hd,hi,h1,h2,h3,h4,h5,h6⟩:=P.legal _ a x y z hk ha hx hy hz
            simp [hk,hw,hv,hi,h1,h2,h3,h4,h5,h6]; omega
          · simp [hk,hw,hv,hx,hy,hz]; omega
      · simp only [if_neg hpar]
        by_cases hc : v=0
        · simp only [if_pos hc]
          split <;> simp [hw,hv,hx,hy,hz]
        · simp only [if_neg hc]
          by_cases hk : s-state d 0<P.q
          · obtain ⟨hd,hi,h1,h2,h3,h4,h5,h6⟩:=P.legal _ a x y z hk ha hx hy hz
            simp [hk,hw,hv,hi,h1,h2,h3,h4,h5,h6]; omega
          · simp [hk,hw,hv,hx,hy,hz]; omega

def zeroTape (T : Nat) := List.replicate (T+1) 0

def sCfg (T s h k l m : Nat) (A B C : List Nat) : Config :=
  cfg s h k l m 0 0 A B C (zeroTape T) (zeroTape T)

def tCfg (T s h k l : Nat) (A B : List Nat) : Config :=
  PCMDecisionTwin.cfg T s h k l A B

theorem source_step (P : Source) (F : Word) (T s h k l m : Nat) (A B C : List Nat)
    (hs:s<P.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) (hx:C.getD m 0<3) :
    step .decision (some (code (source P))) F (sCfg T s h k l m A B C) =
      let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0) (C.getD m 0)
      sCfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.move1) (moveHead l r.move2) (moveHead m r.move3)
        (A.set k r.write1) (B.set l r.write2) (C.set m r.write3) := by
  unfold sCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by exact hs) hw hv hx (by simp [zeroTape]) (by simp [zeroTape])]
  simp [source,zeroTape,moveHead]

def srun (P : Source) (F : Word) (T t : Nat) : Config :=
  iter (step .decision (some (code (source P))) F)
    (sCfg T 0 0 0 0 0 (zeroTape T) (zeroTape T) (zeroTape T)) t

def trun (d : Nat) (F : Word) (T t : Nat) : Config :=
  iter (PCMPolynomialClock.runStep d F)
    (tCfg T 0 0 0 0 (zeroTape T) (zeroTape T)) t

def wrun (P : Source) (d : Nat) (F : Word) (T t : Nat) : Config :=
  iter (step .decision (some (code (spec P d))) F)
    (cfg 0 0 0 0 0 0 0 (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T)) t

def Good (A : List Nat) : Prop := ∀ w∈A,w<3

theorem zero_good (T : Nat) : Good (zeroTape T) := by
  intro w hw; simp [zeroTape] at hw; omega

theorem set_good (A : List Nat) (k w : Nat) (h:Good A) (hw:w<3) : Good (A.set k w) := by
  intro a ha
  rcases List.mem_or_eq_of_mem_set ha with h1|h2
  · exact h _ h1
  · rw [h2]; exact hw

theorem read_good (A : List Nat) (k : Nat) (h:Good A) : A.getD k 0<3 :=
  PCMConjunction.readBound A k h

theorem tape_good (T n : Nat) : Good (tape T n) := by
  intro w hw
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hw
  split
  · decide
  · split <;> decide

theorem source_shape (P : Source) (F : Word) (T t : Nat) :
    ∃ s h k l m A B C, srun P F T t=sCfg T s h k l m A B C ∧
      s≤P.q+1 ∧ h≤F.length+1 ∧ Good A ∧ Good B ∧ Good C := by
  induction t with
  | zero => exact ⟨0,0,0,0,0,zeroTape T,zeroTape T,zeroTape T,rfl,by omega,by omega,
      zero_good T,zero_good T,zero_good T⟩
  | succ t ih =>
    obtain ⟨s,h,k,l,m,A,B,C,he,hs,hh,hA,hB,hC⟩:=ih
    by_cases hl:s<P.q
    · let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0) (C.getD m 0)
      obtain ⟨hd,hi,h1,h2,h3,h4,h5,h6⟩:=P.legal s _ _ _ _ hl (inputSymbol_bound _ _)
        (read_good _ _ hA) (read_good _ _ hB) (read_good _ _ hC)
      refine ⟨r.dest,moveInput F.length h r.inputMove,moveHead k r.move1,moveHead l r.move2,moveHead m r.move3,
        A.set k r.write1,B.set l r.write2,C.set m r.write3,?_,hd,moveInput_bound _ _ _,
        set_good _ _ _ hA h1,set_good _ _ _ hB h3,set_good _ _ _ hC h5⟩
      change step .decision (some (code (source P))) F (srun P F T t)=_
      rw [he,source_step _ _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ hA) (read_good _ _ hB) (read_good _ _ hC)]
    · refine ⟨s,h,k,l,m,A,B,C,?_,hs,hh,hA,hB,hC⟩
      change step .decision (some (code (source P))) F (srun P F T t)=_
      rw [he]
      exact terminal_frozen (show (code (source P)).q≤(sCfg T s h k l m A B C).state by change P.q≤s;omega)

theorem timer_shape (d : Nat) (F : Word) (T t : Nat) :
    ∃ s h k l A B, trun d F T t=tCfg T s h k l A B ∧
      Good A ∧ Good B := by
  induction t with
  | zero => exact ⟨0,0,0,0,zeroTape T,zeroTape T,rfl,zero_good T,zero_good T⟩
  | succ t ih =>
    obtain ⟨s,h,k,l,A,B,he,hA,hB⟩:=ih
    by_cases hl:s<state d 0
    · let r:=PCMPolynomialClock.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
      obtain ⟨hd,hi,h1,h2,h3,h4⟩:=(PCMPolynomialClock.spec d).legal s _ _ _ hl
        (inputSymbol_bound _ _) (read_good _ _ hA) (read_good _ _ hB)
      refine ⟨r.dest,moveInput F.length h r.inputMove,moveHead k r.workMove,moveHead l r.workMove2,
        A.set k r.write,B.set l r.write2,?_,set_good _ _ _ hA h1,set_good _ _ _ hB h3⟩
      change step .decision (some (PCMDecisionTwin.code (PCMPolynomialClock.spec d))) F (trun d F T t)=_
      rw [he,tCfg,PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hl (read_good _ _ hA) (read_good _ _ hB)]
      rfl
    · refine ⟨s,h,k,l,A,B,?_,hA,hB⟩
      change step .decision (some (PCMDecisionTwin.code (PCMPolynomialClock.spec d))) F (trun d F T t)=_
      rw [he]
      exact terminal_frozen (show (PCMDecisionTwin.code (PCMPolynomialClock.spec d)).q≤(tCfg T s h k l A B).state by
        change state d 0≤s;omega)

theorem timer_step (P : Source) (d : Nat) (F : Word) (T s h k l : Nat) (A B : List Nat)
    (hs:s<state d 0) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .decision (some (code (spec P d))) F (tCfg T s h k l A B)=
      step .decision (some (PCMDecisionTwin.code (PCMPolynomialClock.spec d))) F (tCfg T s h k l A B) := by
  change step .decision (some (code (spec P d))) F
    (cfg s h k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T))=_
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by change s<state d 0+P.q+2;omega) hw hv (by simp [zeroTape]) (by simp [zeroTape]) (by simp [zeroTape])]
  rw [tCfg,PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hs hw hv]
  simp [spec,action,hs,cfg,PCMDecisionTwin.cfg,PCMPolynomialClock.spec,zeroTape,moveHead]

theorem timer_mirror (P : Source) (d : Nat) (F : Word) (T t : Nat)
    (h:∀ j<t,(trun d F T j).state<state d 0) : wrun P d F T t=trun d F T t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hm:=ih (fun j hj=>h j (by omega))
    obtain ⟨s,hp,k,l,A,B,he,hA,hB⟩:=timer_shape d F T t
    have hl:=h t (by omega)
    rw [he] at hl
    change s<state d 0 at hl
    change step .decision (some (code (spec P d))) F (wrun P d F T t)=
      step .decision (some (PCMDecisionTwin.code (PCMPolynomialClock.spec d))) F (trun d F T t)
    rw [hm,he]
    exact timer_step _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ hA) (read_good _ _ hB)

theorem timer_ready (P : Source) (d : Nat) (F : Word) (T : Nat)
    (hT:(F.length+2)^d<T) :
    ∃ t, t≤elapsed (F.length+2) d ∧
      wrun P d F T t=oriented d T (state d 0) 0 1 1 (tape T ((F.length+2)^d)) (tape T 0) := by
  let b:=F.length+2
  let t:=elapsed b d
  have hr : trun d F T t=oriented d T (state d 0) 0 1 1 (tape T (b^d)) (tape T 0) :=
    PCMPolynomialClock.allStages d d F T (by omega) hT
  let E:=fun j=> state d 0≤(trun d F T j).state
  have ht:E t := by
    dsimp [E]; rw [hr]
    unfold oriented
    split <;> rfl
  have hE:∃ j,E j:=⟨t,ht⟩
  let j:=Nat.find hE
  have hj:j≤t:=Nat.find_min' hE ht
  have hterm:E j:=Nat.find_spec hE
  have pre:∀ k<j,(trun d F T k).state<state d 0 := by
    intro k hk
    have hn:=Nat.find_min hE hk
    dsimp [E] at hn;omega
  have hsame : trun d F T t=trun d F T j := by
    change iter (runStep d F) _ t=_
    rw [show t=j+(t-j) by omega,iter_add]
    change iter (runStep d F) (trun d F T j) (t-j)=_
    generalize t-j=n
    induction n with
    | zero => rfl
    | succ n ih => rw [iter,ih]; exact terminal_frozen hterm
  exact ⟨j,hj,(timer_mirror P d F T j pre).trans (hsame.symm.trans hr)⟩

def lift (d T L j : Nat) (c : Config) : Config :=
  if d%2=0 then
    cfg (state d 0+c.state) c.inputHead (j+1) 1 (c.workHeads.getD 0 0) (c.workHeads.getD 1 0)
      (c.workHeads.getD 2 0) (tape T L) (tape T 0)
      (c.workCells.getD 0 []) (c.workCells.getD 1 []) (c.workCells.getD 2 [])
  else
    cfg (state d 0+c.state) c.inputHead 1 (j+1) (c.workHeads.getD 0 0) (c.workHeads.getD 1 0)
      (c.workHeads.getD 2 0) (tape T 0) (tape T L)
      (c.workCells.getD 0 []) (c.workCells.getD 1 []) (c.workCells.getD 2 [])

theorem init_lift (P : Source) (d : Nat) (F : Word) (T L : Nat) :
    oriented d T (state d 0) 0 1 1 (tape T L) (tape T 0)=lift d T L 0 (srun P F T 0) := by
  unfold oriented lift
  split <;> rfl

theorem source_tick (P : Source) (d : Nat) (F : Word) (T L j s h k l m : Nat)
    (A B C : List Nat) (hj:j<L) (hT:L<T) (hs:s≤P.q+1) (hh:h≤F.length+1)
    (hA:A.getD k 0<3) (hB:B.getD l 0<3) (hC:C.getD m 0<3) :
    step .decision (some (code (spec P d))) F (lift d T L j (sCfg T s h k l m A B C)) =
      lift d T L (j+1) (step .decision (some (code (source P))) F (sCfg T s h k l m A B C)) := by
  have htimer : (tape T L).getD (j+1) 0=1 := by
    rw [tape_read _ _ _ (by omega)]; simp [show j+1≤L by omega]
  have hz : (tape T 0).getD 1 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  have hstate : state d 0+s<(spec P d).q := by simp [spec];omega
  have hno : ¬state d 0+s<state d 0 := by omega
  have hsub : state d 0+s-state d 0=s := by omega
  have hs0 : (tape T L).set (j+1) 1=tape T L :=
    (congrArg (fun v=>(tape T L).set (j+1) v) htimer.symm).trans (PCMRight.set_same _ _)
  have hz0 : (tape T 0).set 1 0=tape T 0 :=
    (congrArg (fun v=>(tape T 0).set 1 v) hz.symm).trans (PCMRight.set_same _ _)
  by_cases hl:s<P.q
  · rw [source_step _ _ _ _ _ _ _ _ _ _ _ hl hA hB hC]
    by_cases he:d%2=0
    · simp only [lift,he,if_true,sCfg,cfg,List.getD_cons_zero,List.getD_cons_succ]
      change step .decision (some (code (spec P d))) F
        (cfg (state d 0+s) h (j+1) 1 k l m (tape T L) (tape T 0) A B C)=_
      rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstate (by rw [htimer];decide) (by rw [hz];decide) hA hB hC,htimer,hz]
      simp [spec,action,hno,hsub,hl,he,moveHead,hs0,hz0,cfg]
    · simp only [lift,he,if_false,sCfg,cfg,List.getD_cons_zero,List.getD_cons_succ]
      change step .decision (some (code (spec P d))) F
        (cfg (state d 0+s) h 1 (j+1) k l m (tape T 0) (tape T L) A B C)=_
      rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstate (by rw [hz];decide) (by rw [htimer];decide) hA hB hC,htimer,hz]
      simp [spec,action,hno,hsub,hl,he,moveHead,hs0,hz0,cfg]
  · rw [terminal_frozen (show (code (source P)).q≤(sCfg T s h k l m A B C).state by change P.q≤s;omega)]
    by_cases he:d%2=0
    · simp only [lift,he,if_true,sCfg,cfg,List.getD_cons_zero,List.getD_cons_succ]
      change step .decision (some (code (spec P d))) F
        (cfg (state d 0+s) h (j+1) 1 k l m (tape T L) (tape T 0) A B C)=_
      rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstate (by rw [htimer];decide) (by rw [hz];decide) hA hB hC,htimer,hz]
      simp [spec,action,hno,hsub,hl,he,moveHead,moveInput,Nat.min_eq_right hh,hs0,hz0,cfg]
    · simp only [lift,he,if_false,sCfg,cfg,List.getD_cons_zero,List.getD_cons_succ]
      change step .decision (some (code (spec P d))) F
        (cfg (state d 0+s) h 1 (j+1) k l m (tape T 0) (tape T L) A B C)=_
      rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstate (by rw [hz];decide) (by rw [htimer];decide) hA hB hC,htimer,hz]
      simp [spec,action,hno,hsub,hl,he,moveHead,moveInput,Nat.min_eq_right hh,hs0,hz0,cfg]

theorem simulate (P : Source) (d : Nat) (F : Word) (T L j : Nat)
    (hj:j≤L) (hT:L<T) :
    iter (step .decision (some (code (spec P d))) F)
      (oriented d T (state d 0) 0 1 1 (tape T L) (tape T 0)) j=
      lift d T L j (srun P F T j) := by
  induction j with
  | zero => exact init_lift _ _ _ _ _
  | succ j ih =>
    rw [iter,ih (by omega)]
    obtain ⟨s,h,k,l,m,A,B,C,he,hs,hh,hA,hB,hC⟩:=source_shape P F T j
    change step .decision (some (code (spec P d))) F (lift d T L j (srun P F T j))=
      lift d T L (j+1) (step .decision (some (code (source P))) F (srun P F T j))
    rw [he]
    exact source_tick _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hT hs hh
      (read_good _ _ hA) (read_good _ _ hB) (read_good _ _ hC)

theorem verdict (P : Source) (d : Nat) (F : Word) (T L : Nat) (hT:L<T) :
    let c:=step .decision (some (code (spec P d))) F (lift d T L L (srun P F T L))
    c.state=if (srun P F T L).state==P.q then (spec P d).q else (spec P d).q+1 := by
  intro c
  obtain ⟨s,h,k,l,m,A,B,C,he,hs,hh,hA,hB,hC⟩:=source_shape P F T L
  change (step .decision (some (code (spec P d))) F (lift d T L L (srun P F T L))).state=_
  rw [he]
  have ht : (tape T L).getD (L+1) 0=0 := by rw [tape_read _ _ _ (by omega)];simp
  have hz : (tape T 0).getD 1 0=0 := by rw [tape_read _ _ _ (by omega)];simp
  have hstate : state d 0+s<(spec P d).q := by simp [spec];omega
  have hno : ¬state d 0+s<state d 0 := by omega
  have hsub : state d 0+s-state d 0=s := by omega
  by_cases hp : d%2=0
  · simp only [lift,hp,if_true,sCfg,cfg,List.getD_cons_zero,List.getD_cons_succ]
    change (step .decision (some (code (spec P d))) F
      (cfg (state d 0+s) h (L+1) 1 k l m (tape T L) (tape T 0) A B C)).state=_
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstate (by rw [ht];decide) (by rw [hz];decide)
      (read_good _ _ hA) (read_good _ _ hB) (read_good _ _ hC),ht,hz]
    simp [spec,action,hno,hsub,cfg]
    split <;> simp_all
  · simp only [lift,hp,if_false,sCfg,cfg,List.getD_cons_zero,List.getD_cons_succ]
    change (step .decision (some (code (spec P d))) F
      (cfg (state d 0+s) h 1 (L+1) k l m (tape T 0) (tape T L) A B C)).state=_
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstate (by rw [hz];decide) (by rw [ht];decide)
      (read_good _ _ hA) (read_good _ _ hB) (read_good _ _ hC),ht,hz]
    simp [spec,action,hno,hsub,cfg]
    split <;> simp_all

theorem wrapper_run (P : Source) (d : Nat) (F : Word) (T : Nat) (hT:(F.length+2)^d<T) :
    let L:=(F.length+2)^d
    ∃ t, t≤elapsed (F.length+2) d+L+1 ∧
      (wrun P d F T t).state=if (srun P F T L).state==P.q then (spec P d).q else (spec P d).q+1 := by
  intro L
  obtain ⟨t,ht,hr⟩:=timer_ready P d F T hT
  refine ⟨t+L+1,by omega,?_⟩
  unfold wrun
  rw [iter,iter_add]
  change (step .decision (some (code (spec P d))) F
    (iter (step .decision (some (code (spec P d))) F) (wrun P d F T t) L)).state=_
  rw [hr,simulate _ _ _ _ _ _ (by omega) hT]
  exact verdict _ _ _ _ _ hT

def routine (P : PCMDecisionFull.Spec) (e : Nat) : Routine :=
  ⟨ATG.PaperII.Loader.markedCode .decision (code P),List.replicate e false⟩

theorem source_value (P : Source) (F : Word) (e : Nat) :
    let L:=(F.length+2)^(e+1)
    decisionValue (routine (source P) e) (mark F)=((srun P F L L).state==P.q) := by
  intro L
  have hp:=ATG.PaperII.Loader.serialize_exact .decision (code (source P)) (code_legal (source P))
  unfold decisionValue actualLast
  simp only [routine,Routine.degree,List.length_replicate,hp,unmark_mark,Bind.bind,Option.bind,initial_cfg]
  unfold srun sCfg zeroTape
  rw [PCMCutoff.iter_chain]
  rfl

theorem source_prefix (P : Source) (F : Word) (t T : Nat) (ht:t≤T) :
    (srun P F t t).state=(srun P F T t).state := by
  let C:=code (source P)
  let M:=some C
  let f:=step .decision M F
  let X:=makeChain f (initial .decision M t) t
  let Y:=makeChain f (initial .decision M T) T
  have hp:=ATG.PaperII.Loader.serialize_exact .decision C (code_legal (source P))
  have hx : checkRows .decision M F t X=true :=
    (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have hy : checkRows .decision M F T Y=true :=
    (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have he := checked_trace_common_prefix hp ht hy hx
  have hlast := congrArg (fun Z : List Config => (Z.getD t (initial .decision M t)).state) he
  have hidx : t<Y.length := by simp [Y,makeChain_length];omega
  have hproject : ((projectRows t Y).getD t (initial .decision M t)).state =
      (Y.getD t (initial .decision M T)).state := by
    unfold projectRows
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,show t<t+1 by omega,
      List.getElem?_eq_getElem hidx,restrictConfig]
  change (X.getD t (initial .decision M t)).state=((projectRows t Y).getD t (initial .decision M t)).state at hlast
  rw [hproject] at hlast
  unfold Y at hlast
  rw [ATG.PaperII.Loader.makeChain_getD_at _ _ _ T t ht] at hlast
  unfold srun sCfg zeroTape
  rw [PCMCutoff.iter_chain,PCMCutoff.iter_chain]
  simpa [X,Y,f,M,C,initial_cfg] using hlast

theorem wrapper_value (P : Source) (d : Nat) (F : Word) :
    let e:=2*d+4
    let T:=(F.length+2)^(e+1)
    decisionValue (routine (spec P d) e) (mark F)=
      ((wrun P d F T T).state==(spec P d).q) := by
  intro e T
  have hp:=ATG.PaperII.Loader.serialize_exact .decision (code (spec P d)) (code_legal (spec P d))
  unfold decisionValue actualLast
  simp only [routine,Routine.degree,List.length_replicate,hp,unmark_mark,Bind.bind,Option.bind,initial_cfg]
  unfold wrun zeroTape
  rw [PCMCutoff.iter_chain]
  rfl

/-- Genuine exact inclusive fixed-source clock preservation. Three work
tapes may be used arbitrarily by the source; two timer tapes are genuinely
reserved on the wrapper. Both source acceptance on the boundary and
source timeout/rejection retain their original Boolean values. -/
theorem clock_preserving (P : Source) (e : Nat) (F : Word) :
    decisionValue (routine (spec P (e+1)) (2*(e+1)+4)) (mark F) =
      decisionValue (routine (source P) e) (mark F) := by
  rw [wrapper_value,source_value]
  let d:=e+1
  let b:=F.length+2
  let L:=b^d
  let T0:=b^(2*d+4)
  let T:=b^(2*d+4+1)
  obtain ⟨hbound,hL⟩:=PCMPolynomialClock.horizon_bound b d (by dsimp [b];omega)
  have hT : 2*T0≤T := by
    change 2*b^(2*d+4)≤b^(2*d+4+1)
    rw [Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by dsimp [b];omega)
  have hLT : L<T := by change L<T0 at hL; omega
  have hstate := source_prefix P F L T (by omega)
  obtain ⟨t,ht,hr⟩:=wrapper_run P d F T hLT
  change t≤elapsed b d+L+1 at ht
  have htT : t≤T := by change L<T0 at hL; change elapsed b d≤T0 at hbound; omega
  have hterm : (spec P d).q≤(wrun P d F T t).state := by rw [hr];split <;> omega
  have hsame : wrun P d F T T=wrun P d F T t := by
    have he:=congrArg (fun j=>wrun P d F T j) (show T=t+(T-t) by omega)
    change wrun P d F T T=wrun P d F T (t+(T-t)) at he
    rw [he]
    unfold wrun
    rw [iter_add]
    change iter (step .decision (some (code (spec P d))) F) (wrun P d F T t) (T-t)=_
    generalize T-t=n
    induction n with
    | zero=>rfl
    | succ n ih=>rw [iter,ih];exact terminal_frozen hterm
  change ((wrun P d F T T).state==(spec P d).q)=((srun P F L L).state==P.q)
  rw [hsame,hr,hstate]
  cases h : ((srun P F T L).state==P.q)
  · simp [beq_eq_false_iff_ne]
  · simp

#print axioms source_step
#print axioms source_shape
#print axioms timer_mirror
#print axioms timer_ready
#print axioms source_tick
#print axioms wrapper_run
#print axioms source_prefix
#print axioms clock_preserving
end ATG.PaperII.PCMClockSplice
