import PaperIIPCMPreCommit

/-! Exact internal old inclusive source clock on a second real
physical tape. One positive mark consumed **only at a source
transition commit**, not on microsteps. On a blank clock at a live
source entry, reject. Actual source terminal on last positive mark
accepts/rejects normally and is frozen by native semantics. -/
namespace ATG.PaperII.PCMTimedSimulator
open PaperI.Native PCMDecisionTwin PCMVirtualSector
open PCMFiveSector (Packed offset scanValue)
open PCMFiveWrites (heads vals editAll)
open PCMClockSplice (Good zeroTape zero_good read_good)
open PCMSourceSimulator (Source readBase rowBase rowId dest sourceRow writes)
open PCMPreCommit (isCommit)
open PCMSimulatedPrefix (srcRun H D)
open PCMRight (tape tape_read)
open PCMCutoff (iter iter_add)

def action (P : Source) (s a w v : Nat) : PCMDecisionTwin.Action :=
  if v=0 then ⟨(PCMSourceSimulator.spec P).q+1,1,w,1,v,1⟩
  else
    let r:=PCMSourceSimulator.action P s a w
    ⟨r.dest,r.inputMove,r.write,r.workMove,v,(if isCommit P s then 2 else 1)⟩

def spec (P : Source) : PCMDecisionTwin.Spec where
  q:=(PCMSourceSimulator.spec P).q
  action:=action P
  pos:=(PCMSourceSimulator.spec P).pos
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · simp [hw,hv]
    · obtain ⟨hd,hi,hW,hM⟩:=(PCMSourceSimulator.spec P).legal s a w hs ha hw
      change (PCMSourceSimulator.action P s a w).dest≤(PCMSourceSimulator.spec P).q+1 at hd
      simp [PCMSourceSimulator.spec] at hi hW hM
      simp [hd,hi,hW,hM,hv]
      split <;> decide

def lift (T clock k : Nat) (c : Config) : Config :=
  cfg T c.state c.inputHead (c.workHeads.getD 0 0) k (c.workCells.getD 0 []) (tape T clock)

theorem lift_cfg (T clock k s x b : Nat) (A : List Nat) :
    lift T clock k (PCMDecisionCounter.cfg T s x b A)=cfg T s x b k A (tape T clock) := rfl

theorem noncommit_step (P : Source) (F : ATG.PaperII.Word) (T L j s x k : Nat) (A : List Nat)
    (hj:j<L) (hT:L<T) (hs:s<(spec P).q) (hn:isCommit P s=false) (hA:Good A) :
    step .decision (some (code (spec P))) F (lift T L (j+1) (PCMDecisionCounter.cfg T s x k A))=
      lift T L (j+1) (step .decision (some (PCMDecisionCounter.code (PCMPreCommit.spec P))) F
        (PCMDecisionCounter.cfg T s x k A)) := by
  have hv : (tape T L).getD (j+1) 0=1:=by rw [tape_read _ _ _ (by omega)];simp [show j+1≤L by omega]
  have hw:=read_good A k hA
  have hset:(tape T L).set (j+1) 1=tape T L:=(congrArg (fun v=>(tape T L).set (j+1) v) hv.symm).trans (PCMRight.set_same _ _)
  rw [lift_cfg,step_live _ _ _ _ _ _ _ _ _ hs hw (by rw [hv];decide),
    PCMDecisionCounter.step_live (PCMPreCommit.spec P) _ _ _ _ _ _ (show s<(PCMPreCommit.spec P).q from hs) hw]
  rw [hv]
  simp [spec,action,PCMPreCommit.spec,PCMPreCommit.action,hn,lift_cfg,moveHead,hset]

theorem mirror_pre (P : Source) (F : ATG.PaperII.Word) (T L j s x b : Nat) (A : List Nat)
    (hj:j<L) (hT:L<T) (hh:x≤F.length+1) (hA:Good A) (n : Nat)
    (pre:∀ i<n,isCommit P (PCMPreCommit.run P F T s x b A i).state=false ∧
      (PCMPreCommit.run P F T s x b A i).state<(PCMPreCommit.spec P).q) :
    iter (step .decision (some (code (spec P))) F) (cfg T s x b (j+1) A (tape T L)) n=
      lift T L (j+1) (PCMPreCommit.run P F T s x b A n) := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [iter,ih (fun i hi=>pre i (by omega))]
    obtain ⟨v,y,k,B,he,hy,hB⟩:=PCMPreCommit.shape P F T s x b A n hh hA
    obtain ⟨hn,hs⟩:=pre n (by omega)
    rw [he] at hn hs
    change step .decision (some (code (spec P))) F (lift T L (j+1) (PCMPreCommit.run P F T s x b A n))=
      lift T L (j+1) (step .decision (some (PCMDecisionCounter.code (PCMPreCommit.spec P))) F
        (PCMPreCommit.run P F T s x b A n))
    rw [he]
    exact noncommit_step _ _ _ _ _ _ _ _ _ hj hT hs hn hB

theorem commit (P : Source) (F : ATG.PaperII.Word) (T L j r x b : Nat) (A : List Nat)
    (hj:j<L) (hT:L<T) (hr:r<972*P.q) (hA:Good A) :
    step .decision (some (code (spec P))) F
      (cfg T (rowBase P r+130) x b (j+1) A (tape T L))=
      cfg T (dest P (sourceRow P r).dest) (moveInput F.length x (sourceRow P r).inputMove)
        b (j+2) A (tape T L) := by
  have hs:rowBase P r+130<(spec P).q:=by
    change rowBase P r+130<PCMSourceSimulator.q P
    unfold PCMSourceSimulator.q rowBase PCMSourceSimulator.rowWidth
    omega
  have hv : (tape T L).getD (j+1) 0=1:=by rw [tape_read _ _ _ (by omega)];simp [show j+1≤L by omega]
  have ht:(tape T L).set (j+1) 1=tape T L:=(congrArg (fun v=>(tape T L).set (j+1) v) hv.symm).trans (PCMRight.set_same _ _)
  rw [step_live _ _ _ _ _ _ _ _ _ hs (read_good _ _ hA) (by rw [hv];decide),hv]
  obtain ⟨h1,h2,h3⟩:=PCMSourceSimulator.row_decode_base P r 130 hr (by omega)
  simp [spec,action,PCMSourceSimulator.action,h1,h2,h3,PCMPreCommit.at_commit,moveHead,ht]

/-- Actual one-source-transition clock tick. Timer moves exactly one
cell, while physical source simulation microsteps leave it unchanged. -/
theorem tick_source (P : Source) (F : ATG.PaperII.Word) (T L j s x b : Nat)
    (A : List Nat) (H : Nat→Nat) (D : Nat→Nat→Nat)
    (pack:Packed A b L H D) (hs:s<P.q) (hh:x≤F.length+1) (hj:j<L) (hT:L<T)
    (moves:∀ i<5,moveHead (H i) ((writes P (rowId s (inputSymbol F x) (scanValue H D 5))).dir i)≤L) :
    let r:=rowId s (inputSymbol F x) (scanValue H D 5)
    let W:=writes P r
    ∃ t,t≤40*L+152 ∧
      iter (step .decision (some (code (spec P))) F) (cfg T (readBase s) x b (j+1) A (tape T L)) t=
        cfg T (dest P (sourceRow P r).dest) (moveInput F.length x (sourceRow P r).inputMove)
          b (j+2) (editAll W b L H A 5) (tape T L) ∧
      Packed (editAll W b L H A 5) b L (heads W H 5) (vals W H D 5) := by
  intro r W
  have hc:scanValue H D 5<243:=PCMFiveSector.scan_bound A b L H D pack 5 (by decide)
  have hr:r<972*P.q:=by dsimp [r,rowId];have ha:=inputSymbol_bound F x;omega
  obtain ⟨t,ht,he,pre,pp⟩:=PCMPreCommit.first_commit P F T s x b L A H D pack hs hh moves
  have hm:=mirror_pre P F T L j (readBase s) x b A hj hT hh (pack 0 (by decide)).good t pre
  rw [he,lift_cfg] at hm
  refine ⟨t+1,by omega,?_,pp⟩
  rw [iter,hm,commit _ _ _ _ _ _ _ _ _ hj hT hr (pp 0 (by decide)).good]

theorem timeout (P : Source) (F : ATG.PaperII.Word) (T L s x b : Nat) (A : List Nat)
    (hs:s<(spec P).q) (hT:L<T) (hh:x≤F.length+1) (hA:Good A) :
    step .decision (some (code (spec P))) F (cfg T s x b (L+1) A (tape T L))=
      cfg T ((spec P).q+1) x b (L+1) A (tape T L) := by
  have hv:(tape T L).getD (L+1) 0=0:=by rw [tape_read _ _ _ (by omega)];simp
  have ht:(tape T L).set (L+1) 0=tape T L:=(congrArg (fun v=>(tape T L).set (L+1) v) hv.symm).trans (PCMRight.set_same _ _)
  rw [step_live _ _ _ _ _ _ _ _ _ hs (read_good _ _ hA) (by rw [hv];decide),hv]
  simp [spec,action,moveInput,moveHead,Nat.min_eq_right hh,ht]

/-- True source prefix with physical timer position exact at live
states. Early actual terminal freezes and retains its stopping-clock
position, which need not be the later source prefix index. -/
theorem clocked_prefix (P : Source) (F : ATG.PaperII.Word) (T b L n : Nat) (A : List Nat)
    (pack:Packed A b L (fun _=>0) (fun _ _=>0)) (hT:L<T) (hn:n≤L) :
    ∃ u k B,u≤n*(40*L+152) ∧
      iter (step .decision (some (code (spec P))) F) (cfg T 0 0 b 1 A (tape T L)) u=
        cfg T (dest P (srcRun P F L n).state) (srcRun P F L n).inputHead b k B (tape T L) ∧
      Packed B b L (H (srcRun P F L n)) (D (srcRun P F L n)) ∧
      ((srcRun P F L n).state<P.q→k=n+1) := by
  induction n with
  | zero =>
    refine ⟨0,1,A,by simp,?_,?_,fun _=>rfl⟩
    · have h0 : srcRun P F L 0=initial .decision (some (PCMDecisionFull.code P)) L:=rfl
      rw [h0,PCMDecisionFull.initial_cfg]
      simp [PCMDecisionFull.cfg,dest,readBase,P.pos,iter]
    · apply PCMSimulatedPrefix.packed_congr pack
      · intro i hi
        change 0=H (initial .decision (some (PCMDecisionFull.code P)) L) i
        rw [PCMDecisionFull.initial_cfg]
        have hc:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by omega
        rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl
      · intro i hi j hj
        change 0=D (initial .decision (some (PCMDecisionFull.code P)) L) i j
        rw [PCMDecisionFull.initial_cfg]
        have hc:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by omega
        rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp [D,PCMDecisionFull.cfg]
  | succ n ih =>
    obtain ⟨u,k,B,hu,hr,hpack,hk⟩:=ih (by omega)
    let c:=srcRun P F L n
    let c':=srcRun P F L (n+1)
    by_cases hs:c.state<P.q
    · have rel:=PCMSimulatedPrefix.source_relation P F L n (by omega) hs
      let r:=rowId c.state (inputSymbol F c.inputHead) (scanValue (H c) (D c) 5)
      let W:=writes P r
      obtain ⟨hstate,hinput,hhead,hdata,hmoves⟩:=rel
      obtain ⟨s,x,m,l,p,q,k1,A1,B1,C1,E1,G1,he,hs',hx,rest⟩:=PCMSimulatedPrefix.shape P F L n
      have hbound:c.inputHead≤F.length+1:=by change (srcRun P F L n).inputHead≤F.length+1;rw [he];exact hx
      obtain ⟨t,ht,hstep,hp⟩:=tick_source P F T L n c.state c.inputHead b
        B (H c) (D c) hpack hs hbound (by omega) hT hmoves
      refine ⟨u+t,n+2,editAll W b L (H c) B 5,by rw [Nat.succ_mul];omega,?_,?_,fun _=>by omega⟩
      rw [iter_add,hr,hk hs]
      change iter (step .decision (some (code (spec P))) F) (cfg T (dest P c.state) c.inputHead b (n+1) B (tape T L)) t=_
      rw [dest,if_pos hs,hstep,←hstate,←hinput]
      exact PCMSimulatedPrefix.packed_congr hp (fun i hi=>(hhead i hi).symm) (fun i hi j hj=>(hdata i hi j hj).symm)
    · have hf:c'=c:=by
        change step .decision (some (PCMDecisionFull.code P)) F c=c
        exact terminal_frozen (show (PCMDecisionFull.code P).q≤c.state by change P.q≤c.state;omega)
      refine ⟨u,k,B,by rw [Nat.succ_mul];omega,?_,?_,?_⟩
      · change iter (step .decision (some (code (spec P))) F) (cfg T 0 0 b 1 A (tape T L)) u=
          cfg T (dest P c'.state) c'.inputHead b k B (tape T L)
        rw [hf];exact hr
      · change Packed B b L (H c') (D c')
        rw [hf];exact hpack
      · change c'.state<P.q→k=n+1+1
        rw [hf]
        intro hc;exact False.elim (hs hc)

/-- Actual terminal decision at exact L source steps (including
timeout) from literal packed blank source + exact unary physical timer. -/
theorem exact_stop (P : Source) (F : ATG.PaperII.Word) (T b L : Nat) (A : List Nat)
    (pack:Packed A b L (fun _=>0) (fun _ _=>0)) (hT:L<T) :
    ∃ t c,t≤L*(40*L+152)+1 ∧
      iter (step .decision (some (code (spec P))) F) (cfg T 0 0 b 1 A (tape T L)) t=c ∧
      c.state=if (srcRun P F L L).state==P.q then (spec P).q else (spec P).q+1 := by
  obtain ⟨u,k,B,hu,hr,hpack,hk⟩:=clocked_prefix P F T b L L A pack hT (by omega)
  let c:=srcRun P F L L
  by_cases hs:c.state<P.q
  · have hq:dest P c.state<(spec P).q:=by
      rw [dest,if_pos hs]
      change readBase c.state<PCMSourceSimulator.q P
      unfold PCMSourceSimulator.q rowBase PCMSourceSimulator.limit readBase PCMSourceSimulator.readWidth PCMFiveSector.q PCMSourceSimulator.rowWidth
      omega
    obtain ⟨s,x,k1,l,m,n,p,A1,B1,C1,E1,G1,he,hs',hx,rest⟩:=PCMSimulatedPrefix.shape P F L L
    have hh:c.inputHead≤F.length+1:=by change (srcRun P F L L).inputHead≤F.length+1;rw [he];exact hx
    let c0:=cfg T ((spec P).q+1) c.inputHead b (L+1) B (tape T L)
    refine ⟨u+1,c0,by omega,?_,?_⟩
    · rw [iter,hr,hk hs]
      exact timeout P F T L (dest P c.state) c.inputHead b B hq hT hh (hpack 0 (by decide)).good
    · have hne:c.state≠P.q:=by omega
      change (spec P).q+1=if c.state==P.q then _ else _
      simp [hne]
  · refine ⟨u,cfg T (dest P c.state) c.inputHead b k B (tape T L),by omega,hr,?_⟩
    change dest P c.state=if c.state==P.q then _ else _
    simp [dest,hs,spec,PCMSourceSimulator.spec,beq_iff_eq]

#print axioms tick_source
#print axioms clocked_prefix
#print axioms exact_stop
end ATG.PaperII.PCMTimedSimulator
