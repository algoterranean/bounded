import PaperIIPCMNormalizeSearch

/-! Native one-symbol delayed stream transformation. For a source
which genuinely accepts and produces logical word ++ [true], hold
its pending final symbol in finite control (0=none, 1=false, 2=true).
Only on another genuine append emit the preceding symbol. On actual
source terminal discard the pending final marker. Header mode emits
a true for every logical bit and a false delimiter at genuine terminal;
data mode emits each actual logical bit and no terminal marker.
This is literal bounded finite-state lookahead, not a hidden output
buffer or speculative oracle. Both source work tapes remain physical. -/
namespace ATG.PaperII.PCMPairLookahead
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good zeroTape zero_good read_good set_good)
open PCMCutoff (iter iter_add)
open PCMNormalizeSearch (TotalRaw baseRun)

def q (P : Spec) := 3*(P.q+2)
def pendingWord (p : Nat) : Word := appendAction .search p
def mapOut (header : Bool) (w : Word) : Word :=
  if header then w.map (fun _=>true) else w

def pendingAction (header : Bool) (p : Nat) : Nat :=
  if p=0 then 0 else if header then 2 else p

def action (P : Spec) (header : Bool) (s a w v : Nat) : Action :=
  if s/3<P.q then
    let r:=P.action (s/3) a w v
    ⟨3*r.dest+(if r.out=0 then s%3 else r.out),r.inputMove,r.write,r.workMove,r.write2,r.workMove2,
      (if r.out=0 then 0 else pendingAction header (s%3))⟩
  else ⟨q P,1,w,1,v,1,(if header then 1 else 0)⟩

def spec (P : Spec) (header : Bool) : Spec where
  q:=q P
  action:=action P header
  pos:=by unfold q;omega
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=P.legal _ _ _ _ h ha hw hv
      have hp:s%3<3:=by omega
      simp only [hi,h1,h2,h3,h4,true_and]
      constructor
      · unfold q;split <;> omega
      · unfold pendingAction
        split <;> try omega
        split <;> try omega
        split <;> omega
    · simp [hw,hv];split <;> decide

theorem map_append (M : Bool) (a b : Word) :
    mapOut M (a++b)=mapOut M a++mapOut M b := by cases M <;> simp [mapOut]

theorem pending_emit (M : Bool) (p : Nat) (hp:p<3) :
    appendAction .search (pendingAction M p)=mapOut M (pendingWord p) := by
  have hc:p=0 ∨ p=1 ∨ p=2:=by omega
  rcases hc with rfl|rfl|rfl <;> cases M <;> decide

theorem pending_zero : pendingWord 0=[] := rfl

theorem pending_nonzero (p : Nat) (hp:p<3) (hn:p≠0) :
    pendingWord p=[p==2] := by
  have hc:p=1 ∨ p=2:=by omega
  rcases hc with rfl|rfl <;> rfl

theorem encMod (s p : Nat) (hp:p<3) : (3*s+p)/3=s ∧ (3*s+p)%3=p := by omega

def runDelay (P : Spec) (M : Bool) (F : Word) (T n : Nat) : Config :=
  iter (step .search (some (code (spec P M))) F) (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) n

theorem delayStep (P : Spec) (M : Bool) (F : Word) (T s h k l p : Nat) (A B : List Nat) (pre : Word)
    (hs:s<P.q) (hp:p<3) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
    let p':=if r.out=0 then p else r.out
    let pre':=if r.out=0 then pre else pre++pendingWord p
    step .search (some (code (spec P M))) F (cfg T (3*s+p) h k l A B (mapOut M pre))=
      cfg T (3*r.dest+p') (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
        (A.set k r.write) (B.set l r.write2) (mapOut M pre') := by
  intro r p' pre'
  have hq:3*s+p<(spec P M).q:=by change 3*s+p<q P;unfold q;omega
  rw [step_live _ _ _ _ _ _ _ _ _ _ hq hw hv]
  obtain ⟨he,hmod⟩:=encMod s p hp
  simp only [spec,action,he,hmod,if_pos hs]
  change cfg T (3*r.dest+(if r.out=0 then p else r.out)) (moveInput F.length h r.inputMove)
    (moveHead k r.workMove) (moveHead l r.workMove2) (A.set k r.write) (B.set l r.write2)
    (mapOut M pre++appendAction .search (if r.out=0 then 0 else pendingAction M p))=_
  by_cases hO:r.out=0
  · simp [hO,p',pre',appendAction]
  · simp [hO,p',pre',map_append,pending_emit M p hp]

theorem prefixRun (P : Spec) (M : Bool) (F : Word) (T n : Nat)
    (live:∀ j<n,(baseRun P F T j).state<P.q) :
    ∃ s h k l p A B pre,
      baseRun P F T n=cfg T s h k l A B (pre++pendingWord p) ∧
      runDelay P M F T n=cfg T (3*s+p) h k l A B (mapOut M pre) ∧
      p<3 ∧ (p=0→pre=[]) ∧ h≤F.length+1 ∧ Good A ∧ Good B := by
  induction n with
  | zero=>exact ⟨0,0,0,0,0,zeroTape T,zeroTape T,[],rfl,by cases M <;> rfl,by decide,fun _=>rfl,by omega,zero_good _,zero_good _⟩
  | succ n ih =>
    obtain ⟨s,h,k,l,p,A,B,pre,ho,hr,hp,hpre,hh,gA,gB⟩:=ih (fun j hj=>live j (by omega))
    have hLive:=live n (by omega)
    rw [ho] at hLive
    change s<P.q at hLive
    let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
    obtain ⟨hd,hi,h1,h2,h3,h4,hO⟩:=P.legal s _ _ _ hLive (inputSymbol_bound _ _) (read_good _ _ gA) (read_good _ _ gB)
    have hstep:=delayStep P M F T s h k l p A B pre hLive hp (read_good _ _ gA) (read_good _ _ gB)
    change step .search (some (code (spec P M))) F (cfg T (3*s+p) h k l A B (mapOut M pre))=
      cfg T (3*r.dest+(if r.out=0 then p else r.out)) (moveInput F.length h r.inputMove)
        (moveHead k r.workMove) (moveHead l r.workMove2) (A.set k r.write) (B.set l r.write2)
        (mapOut M (if r.out=0 then pre else pre++pendingWord p)) at hstep
    by_cases hz:r.out=0
    · refine ⟨r.dest,moveInput F.length h r.inputMove,moveHead k r.workMove,moveHead l r.workMove2,p,
        A.set k r.write,B.set l r.write2,pre,?_,?_,hp,hpre,moveInput_bound _ _ _,set_good _ _ _ gA h1,set_good _ _ _ gB h3⟩
      · change step .search (some (code P)) F (baseRun P F T n)=_
        rw [ho,step_live _ _ _ _ _ _ _ _ _ _ hLive (read_good _ _ gA) (read_good _ _ gB)]
        change cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
          (A.set k r.write) (B.set l r.write2) ((pre++pendingWord p)++appendAction .search r.out)=_
        simp [hz,appendAction]
      · change step .search (some (code (spec P M))) F (runDelay P M F T n)=_
        rw [hr]
        simpa only [hz,if_true] using hstep
    · refine ⟨r.dest,moveInput F.length h r.inputMove,moveHead k r.workMove,moveHead l r.workMove2,r.out,
        A.set k r.write,B.set l r.write2,pre++pendingWord p,?_,?_,hO,by intro h;exact False.elim (hz h),
        moveInput_bound _ _ _,set_good _ _ _ gA h1,set_good _ _ _ gB h3⟩
      · change step .search (some (code P)) F (baseRun P F T n)=_
        rw [ho,step_live _ _ _ _ _ _ _ _ _ _ hLive (read_good _ _ gA) (read_good _ _ gB)]
        rfl
      · change step .search (some (code (spec P M))) F (runDelay P M F T n)=_
        rw [hr]
        simpa only [hz,if_false] using hstep

theorem delayedTerminal (P : Spec) (M : Bool) (F : Word) (T n : Nat) (w : Word)
    (hs:(baseRun P F T n).state=P.q) (ho:(baseRun P F T n).output=mark w) :
    ∃ t≤n+1,(runDelay P M F T t).state=(spec P M).q ∧
      (runDelay P M F T t).output=(if M then List.replicate w.length true++[false] else w) := by
  let E:=fun j=>P.q≤(baseRun P F T j).state
  have hE:∃ j,E j:=⟨n,by dsimp [E];rw [hs]⟩
  let j:=Nat.find hE
  have hj:j≤n:=Nat.find_min' hE (by dsimp [E];rw [hs])
  have hJ:E j:=Nat.find_spec hE
  have pre:∀ i<j,(baseRun P F T i).state<P.q:=by
    intro i hi
    have hn:=Nat.find_min hE hi
    dsimp [E] at hn;omega
  have he:baseRun P F T n=baseRun P F T j:=by
    unfold baseRun PCMSearchPhase.run
    rw [show n=j+(n-j) by omega,iter_add]
    change iter (step .search (some (code P)) F) (baseRun P F T j) (n-j)=_
    generalize n-j=k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hJ
  obtain ⟨s,h,k,l,p,A,B,u,hcfg,hr,hp,hpre,hh,gA,gB⟩:=prefixRun P M F T j pre
  rw [he,hcfg] at hs ho
  change s=P.q at hs
  change u++pendingWord p=mark w at ho
  have hn:p≠0:=by
    intro h0
    have he0:=hpre h0
    subst p;rw [he0,pending_zero] at ho
    simp [mark] at ho
  have hpend:pendingWord p=[p==2]:=pending_nonzero p hp hn
  rw [hpend] at ho
  have hlen:u.length=w.length:=by
    have h:=congrArg List.length ho
    simp [mark] at h
    omega
  have hu:u=w:=by
    have h:=congrArg (List.take u.length) ho
    simpa [mark,←hlen] using h
  have hq:3*s+p<(spec P M).q:=by change 3*s+p<q P;unfold q;omega
  have hstep:=step_live (spec P M) F T (3*s+p) h k l A B (mapOut M u) hq (read_good _ _ gA) (read_good _ _ gB)
  have hdiv:(3*s+p)/3=s:=(encMod s p hp).1
  have hnL:¬s<P.q:=by omega
  simp [spec,action,hdiv,hnL,moveInput,moveHead,hh,appendAction] at hstep
  have hrun:runDelay P M F T (j+1)=cfg T (q P) h k l A B (if M then List.replicate w.length true++[false] else w):=by
    change step .search (some (code (spec P M))) F (runDelay P M F T j)=_
    rw [hr]
    simp only [spec]
    rw [hstep,hu]
    cases M <;> simp [mapOut,List.map_const']
  exact ⟨j+1,by omega,by rw [hrun];rfl,by rw [hrun];rfl⟩

#print axioms delayStep
#print axioms prefixRun
#print axioms delayedTerminal
end ATG.PaperII.PCMPairLookahead
