import PaperIIPCMRemaining1047

/-! Actual serial conjunction for arbitrary two-work decision phases.
Four native decision work tapes are allocated as two disjoint pairs;
the fifth is genuinely blank. The first phase may read/write its two
tapes but not the second phase's pair. A real left-sentinel rewind
precedes phase 2; rejection bypasses phase 2. -/
namespace ATG.PaperII.PCMQuadConjunction
open PaperI.Native PCMDecisionFull PCMClocked
open PCMClockSplice (Good zeroTape zero_good read_good set_good)
open PCMCutoff (iter iter_add iter_shift)
open PCMTwinEmbed (run shape)
abbrev Twin := PCMDecisionTwin.Spec

def q (P Q : Twin) := P.q+2+Q.q

def action (P Q : Twin) (s a w v x y z : Nat) : Action :=
  if s<P.q then
    let r:=P.action s a w v
    ⟨r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,x,1,y,1,z,1⟩
  else if s=P.q then
    if a=0 then ⟨P.q+2,1,w,1,v,1,x,1,y,1,z,1⟩
    else ⟨P.q,0,w,1,v,1,x,1,y,1,z,1⟩
  else if s=P.q+1 then ⟨q P Q+1,1,w,1,v,1,x,1,y,1,z,1⟩
  else
    let r:=Q.action (s-(P.q+2)) a x y
    ⟨P.q+2+r.dest,r.inputMove,w,1,v,1,r.write,r.workMove,r.write2,r.workMove2,z,1⟩

def spec (P Q : Twin) : PCMDecisionFull.Spec where
  q:=q P Q
  action:=action P Q
  pos:=by unfold q;omega
  legal:=by
    intro s a w v x y z hs ha hw hv hx hy hz
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,h1,h2,h3,h4⟩:=P.legal s a w v h ha hw hv
      simp [q,hi,h1,h2,h3,h4,hx,hy,hz];omega
    · split
      · split <;> simp [q,hw,hv,hx,hy,hz] <;> omega
      · split
        · simp [hw,hv,hx,hy,hz]
        · rename_i h1 h2
          have hq:s-(P.q+2)<Q.q:=by unfold q at hs;omega
          obtain ⟨hd,hi,h1,h2,h3,h4⟩:=Q.legal _ a x y hq ha hx hy
          simp [q,hi,h1,h2,h3,h4,hw,hv,hz];omega

def drun (P : Twin) (F : Word) (T t : Nat) : Config :=
  run P F (PCMDecisionTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) t

def crun (P Q : Twin) (F : Word) (T t : Nat) : Config :=
  iter (step .decision (some (code (spec P Q))) F)
    (cfg 0 0 0 0 0 0 0 (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T)) t

def lift1 (T : Nat) (c : Config) : Config :=
  cfg c.state c.inputHead (c.workHeads.getD 0 0) (c.workHeads.getD 1 0) 0 0 0
    (c.workCells.getD 0 []) (c.workCells.getD 1 []) (zeroTape T) (zeroTape T) (zeroTape T)

def lift2 (P : Twin) (T k l : Nat) (A B : List Nat) (c : Config) : Config :=
  cfg (P.q+2+c.state) c.inputHead k l (c.workHeads.getD 0 0) (c.workHeads.getD 1 0) 0
    A B (c.workCells.getD 0 []) (c.workCells.getD 1 []) (zeroTape T)

theorem shape_bound (P : Twin) (F : Word) (T t : Nat) :
    ∃ s h k l A B,drun P F T t=PCMDecisionTwin.cfg T s h k l A B ∧
      s≤P.q+1 ∧ h≤F.length+1 ∧ Good A ∧ Good B := by
  induction t with
  | zero=>exact ⟨0,0,0,0,zeroTape T,zeroTape T,rfl,by omega,by omega,zero_good _,zero_good _⟩
  | succ t ih =>
    obtain ⟨s,h,k,l,A,B,he,hs,hh,gA,gB⟩:=ih
    by_cases hl:s<P.q
    · let a:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
      obtain ⟨hd,hi,h1,h2,h3,h4⟩:=P.legal s _ _ _ hl (inputSymbol_bound _ _) (read_good _ _ gA) (read_good _ _ gB)
      refine ⟨a.dest,moveInput F.length h a.inputMove,moveHead k a.workMove,moveHead l a.workMove2,
        A.set k a.write,B.set l a.write2,?_,hd,moveInput_bound _ _ _,set_good _ _ _ gA h1,set_good _ _ _ gB h3⟩
      change step .decision (some (PCMDecisionTwin.code P)) F (drun P F T t)=_
      rw [he,PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hl (read_good _ _ gA) (read_good _ _ gB)]
    · refine ⟨s,h,k,l,A,B,?_,hs,hh,gA,gB⟩
      change step .decision (some (PCMDecisionTwin.code P)) F (drun P F T t)=_
      rw [he]
      exact terminal_frozen (show (PCMDecisionTwin.code P).q≤(PCMDecisionTwin.cfg T s h k l A B).state by change P.q≤s;omega)

theorem firstStep (P Q : Twin) (F : Word) (T s h k l : Nat) (A B : List Nat)
    (hs:s<P.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .decision (some (code (spec P Q))) F (lift1 T (PCMDecisionTwin.cfg T s h k l A B)) =
      lift1 T (step .decision (some (PCMDecisionTwin.code P)) F (PCMDecisionTwin.cfg T s h k l A B)) := by
  change step .decision (some (code (spec P Q))) F
    (cfg s h k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T))=_
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by change s<q P Q;unfold q;omega) hw hv
    (by simp [zeroTape]) (by simp [zeroTape]) (by simp [zeroTape]),
    PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hs hw hv]
  simp [lift1,PCMDecisionTwin.cfg,spec,action,hs,moveHead]

theorem firstMirror (P Q : Twin) (F : Word) (T t : Nat)
    (pre:∀ j<t,(drun P F T j).state<P.q) :
    crun P Q F T t=lift1 T (drun P F T t) := by
  induction t with
  | zero=>rfl
  | succ n ih=>
    have hm:=ih (fun j hj=>pre j (by omega))
    obtain ⟨s,h,k,l,A,B,he,hs,hh,gA,gB⟩:=shape_bound P F T n
    have hl:=pre n (by omega)
    rw [he] at hl
    change s<P.q at hl
    change step .decision (some (code (spec P Q))) F (crun P Q F T n)=
      lift1 T (step .decision (some (PCMDecisionTwin.code P)) F (drun P F T n))
    rw [hm,he]
    exact firstStep _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ gA) (read_good _ _ gB)

theorem rewindStep (P Q : Twin) (F : Word) (T h k l : Nat) (A B : List Nat)
    (hh:0<h) (hF:h≤F.length+1) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .decision (some (code (spec P Q))) F
      (cfg P.q h k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T))=
      cfg P.q (h-1) k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T) := by
  have hq:P.q<(spec P Q).q:=by change P.q<q P Q;unfold q;omega
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hw hv
    (by simp [zeroTape]) (by simp [zeroTape]) (by simp [zeroTape])]
  simp [spec,action,PCMFiniteClock.input_nonleft hh,moveInput,moveHead,Nat.min_eq_right (show h-1≤F.length+1 by omega)]

theorem rewind (P Q : Twin) (F : Word) (T h k l : Nat) (A B : List Nat)
    (hF:h≤F.length+1) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    iter (step .decision (some (code (spec P Q))) F)
      (cfg P.q h k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T)) h=
      cfg P.q 0 k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T) := by
  induction h with
  | zero=>rfl
  | succ h ih=>
    rw [iter_shift,rewindStep _ _ _ _ _ _ _ _ _ (by omega) (by omega) hw hv]
    exact ih (by omega)

theorem enter (P Q : Twin) (F : Word) (T k l : Nat) (A B : List Nat)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .decision (some (code (spec P Q))) F
      (cfg P.q 0 k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T))=
      cfg (P.q+2) 0 k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T) := by
  have hq:P.q<(spec P Q).q:=by change P.q<q P Q;unfold q;omega
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hw hv
    (by simp [zeroTape]) (by simp [zeroTape]) (by simp [zeroTape])]
  simp [spec,action,inputSymbol,moveInput,moveHead]

theorem reject (P Q : Twin) (F : Word) (T h k l : Nat) (A B : List Nat)
    (hh:h≤F.length+1) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .decision (some (code (spec P Q))) F
      (cfg (P.q+1) h k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T))=
      cfg ((spec P Q).q+1) h k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T) := by
  have hq:P.q+1<(spec P Q).q:=by change P.q+1<q P Q;unfold q;omega
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hw hv
    (by simp [zeroTape]) (by simp [zeroTape]) (by simp [zeroTape])]
  simp [spec,action,show ¬P.q+1<P.q by omega,moveInput,moveHead,Nat.min_eq_right hh]

theorem secondStep (P Q : Twin) (F : Word) (T k l s h m n : Nat) (A B C D : List Nat)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) (hx:C.getD m 0<3) (hy:D.getD n 0<3) :
    step .decision (some (code (spec P Q))) F (lift2 P T k l A B (PCMDecisionTwin.cfg T s h m n C D))=
      lift2 P T k l A B (step .decision (some (PCMDecisionTwin.code Q)) F (PCMDecisionTwin.cfg T s h m n C D)) := by
  by_cases hs:s<Q.q
  · change step .decision (some (code (spec P Q))) F (cfg (P.q+2+s) h k l m n 0 A B C D (zeroTape T))=_
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by change P.q+2+s<q P Q;unfold q;omega) hw hv hx hy (by simp [zeroTape]),
      PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hs hx hy]
    simp [lift2,PCMDecisionTwin.cfg,spec,action,show ¬P.q+2+s<P.q by omega,
      show P.q+2+s≠P.q by omega,show P.q+2+s≠P.q+1 by omega,moveHead]
  · rw [terminal_frozen (show (code (spec P Q)).q≤(lift2 P T k l A B (PCMDecisionTwin.cfg T s h m n C D)).state by
      change q P Q≤P.q+2+s;unfold q;omega),
      terminal_frozen (show (PCMDecisionTwin.code Q).q≤(PCMDecisionTwin.cfg T s h m n C D).state by change Q.q≤s;omega)]

theorem secondMirror (P Q : Twin) (F : Word) (T k l t : Nat) (A B : List Nat)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    iter (step .decision (some (code (spec P Q))) F)
      (cfg (P.q+2) 0 k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T)) t =
      lift2 P T k l A B (drun Q F T t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [iter,ih]
    obtain ⟨s,h,m,n,C,D,he,hs,hh,gC,gD⟩:=shape_bound Q F T t
    change step .decision (some (code (spec P Q))) F (lift2 P T k l A B (drun Q F T t))=
      lift2 P T k l A B (step .decision (some (PCMDecisionTwin.code Q)) F (drun Q F T t))
    rw [he]
    exact secondStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hv (read_good _ _ gC) (read_good _ _ gD)

theorem combinedRun (P Q : Twin) (F : Word) (T t u : Nat)
    (hP:P.q≤(drun P F T t).state) (hQ:Q.q≤(drun Q F T u).state) :
    ∃ n c,n≤t+u+F.length+2 ∧ crun P Q F T n=c ∧
      c.state=if ((drun P F T t).state==P.q && (drun Q F T u).state==Q.q)
        then q P Q else q P Q+1 := by
  let E:=fun j=>P.q≤(drun P F T j).state
  have hE:∃ j,E j:=⟨t,hP⟩
  let j:=Nat.find hE
  have hj:j≤t:=Nat.find_min' hE hP
  have hJ:E j:=Nat.find_spec hE
  have pre:∀ i<j,(drun P F T i).state<P.q:=by
    intro i hi
    have hn:=Nat.find_min hE hi
    dsimp [E] at hn;omega
  have he:drun P F T t=drun P F T j:=by
    unfold drun run
    rw [show t=j+(t-j) by omega,iter_add]
    change iter (step .decision (some (PCMDecisionTwin.code P)) F) (drun P F T j) (t-j)=_
    generalize t-j=k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hJ
  obtain ⟨s,h,k,l,A,B,hcfg,hs,hh,gA,gB⟩:=shape_bound P F T j
  have hsT:P.q≤s:=by simpa [E,hcfg,PCMDecisionTwin.cfg] using hJ
  have hm:=firstMirror P Q F T j pre
  rw [hcfg] at hm
  change crun P Q F T j=cfg s h k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T) at hm
  have hw:=read_good A k gA
  have hv:=read_good B l gB
  have hcase:s=P.q ∨ s=P.q+1:=by omega
  rcases hcase with rfl|rfl
  · let f:=step .decision (some (code (spec P Q))) F
    let c0:=cfg 0 0 0 0 0 0 0 (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T)
    have h1:crun P Q F T (j+h)=cfg P.q 0 k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T):=by
      change iter f c0 (j+h)=_
      rw [iter_add f c0 j h]
      change iter f (crun P Q F T j) h=_
      rw [hm];exact rewind _ _ _ _ _ _ _ _ _ hh hw hv
    have h2:crun P Q F T (j+h+1)=cfg (P.q+2) 0 k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T):=by
      change f (crun P Q F T (j+h))=_
      rw [h1];exact enter _ _ _ _ _ _ _ _ hw hv
    have h3:crun P Q F T (j+h+1+u)=lift2 P T k l A B (drun Q F T u):=by
      change iter f c0 (j+h+1+u)=_
      rw [iter_add f c0 (j+h+1) u]
      change iter f (crun P Q F T (j+h+1)) u=_
      rw [h2];exact secondMirror _ _ _ _ _ _ _ _ _ hw hv
    obtain ⟨s2,h2',m,n,C,D,he2,hs2,hh2,gC,gD⟩:=shape_bound Q F T u
    rw [he2] at hQ
    change Q.q≤s2 at hQ
    refine ⟨j+h+1+u,lift2 P T k l A B (drun Q F T u),by omega,h3,?_⟩
    rw [he,hcfg,he2]
    have hc:s2=Q.q ∨ s2=Q.q+1:=by omega
    rcases hc with rfl|rfl
    · simp [lift2,PCMDecisionTwin.cfg,cfg,q]
    · have hb:(Q.q+1==Q.q)=false:=beq_eq_false_iff_ne.mpr (by omega)
      simp [lift2,PCMDecisionTwin.cfg,cfg,q,Nat.add_assoc,hb]
  · refine ⟨j+1,cfg (q P Q+1) h k l 0 0 0 A B (zeroTape T) (zeroTape T) (zeroTape T),by omega,?_,?_⟩
    · change step .decision (some (code (spec P Q))) F (crun P Q F T j)=_
      rw [hm]
      exact reject _ _ _ _ _ _ _ _ _ hh hw hv
    · rw [he,hcfg]
      have hb:(P.q+1==P.q)=false:=beq_eq_false_iff_ne.mpr (by omega)
      simp [PCMDecisionTwin.cfg,cfg,hb]

#print axioms combinedRun
#print axioms shape_bound
#print axioms firstMirror
#print axioms rewind
#print axioms secondMirror
end ATG.PaperII.PCMQuadConjunction
