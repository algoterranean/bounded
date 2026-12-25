import PaperIIPCMReuseTwin

/-! Reuse the physically erased inactive clock tape as the packed source
tape. Only TWO physical work tapes are ever used. The erased timer is
not assumed blank: its real bottom trit 2 becomes the first packed
boundary, and the head must physically move left from cell 1 to 0. -/
namespace ATG.PaperII.PCMTwoClockWrapper
open PaperI.Native PCMDecisionTwin PCMClocked
open PCMClockSplice (Good zeroTape zero_good tape_good read_good)
open PCMRight (tape)
open PCMFiveSector (offset)
open PCMCutoff (iter iter_add iter_chain)
open PCMReuseTwin (embed cfg2 lift RuleAt)
abbrev Source := PCMDecisionFull.Spec

def timerEnd (d : Nat) := (PCMPolynomialClock.spec d).q
def initO (d : Nat) := timerEnd d+1
def backO (d : Nat) := initO d+PCMInitPacked.spec.q
def simO (d : Nat) := backO d+PCMRewindTwin.spec.q
def q (P : Source) (d : Nat) := simO d+(PCMTimedSimulator.spec P).q
def swap (d : Nat) : Bool := decide (d%2=0)

def phase (M : Bool) (Q : Spec) (o s a w v : Nat) : Action :=
  if M then embed M o (Q.action s a v w) else embed M o (Q.action s a w v)

def action (P : Source) (d s a w v : Nat) : Action :=
  if s<timerEnd d then phase false (PCMPolynomialClock.spec d) 0 s a w v
  else if s=timerEnd d then
    if swap d then ⟨initO d+1,1,w,1,v,0⟩ else ⟨initO d+1,1,w,0,v,1⟩
  else if s<backO d then phase (swap d) PCMInitPacked.spec (initO d) (s-initO d) a w v
  else if s<simO d then phase (swap d) PCMRewindTwin.spec (backO d) (s-backO d) a w v
  else phase (swap d) (PCMTimedSimulator.spec P) (simO d) (s-simO d) a w v

def LegalAction (q : Nat) (r : Action) : Prop :=
  r.dest≤q+1 ∧ r.inputMove<3 ∧ r.write<3 ∧ r.workMove<3 ∧ r.write2<3 ∧ r.workMove2<3

theorem phase_legal (M : Bool) (Q : Spec) (o q s a w v : Nat)
    (hO:o+Q.q≤q) (hs:s<Q.q) (ha:a<4) (hw:w<3) (hv:v<3) :
    LegalAction q (phase M Q o s a w v) := by
  cases M with
  | false =>
    obtain ⟨hd,hi,h1,h2,h3,h4⟩:=Q.legal s a w v hs ha hw hv
    simp [phase,embed,LegalAction,hi,h1,h2,h3,h4];omega
  | true =>
    obtain ⟨hd,hi,h1,h2,h3,h4⟩:=Q.legal s a v w hs ha hv hw
    simp [phase,embed,LegalAction,hi,h1,h2,h3,h4];omega

def spec (P : Source) (d : Nat) : Spec where
  q:=q P d
  action:=action P d
  pos:=by unfold q simO backO initO;omega
  legal:=by
    intro s a w v hs ha hw hv
    change LegalAction (q P d) (action P d s a w v)
    unfold action
    split
    · rename_i h
      exact phase_legal _ _ _ _ _ _ _ _ (by change 0+timerEnd d≤q P d;unfold q simO backO initO;omega) h ha hw hv
    · split
      · have hq:initO d≤q P d:=by unfold q simO backO;omega
        split <;> simp [LegalAction,hw,hv] <;> omega
      · split
        · rename_i h1 h2 h3
          exact phase_legal _ _ _ _ _ _ _ _ (by change backO d≤q P d;unfold q simO;omega)
            (by unfold backO at h3;unfold initO at *;omega) ha hw hv
        · split
          · rename_i h1 h2 h3 h4
            exact phase_legal _ _ _ _ _ _ _ _ (by change simO d≤q P d;unfold q;omega)
              (by unfold simO at h4;omega) ha hw hv
          · rename_i h1 h2 h3 h4
            exact phase_legal _ _ _ _ _ _ _ _ (by unfold q;omega)
              (by unfold q at hs;omega) ha hw hv

theorem timer_at (P : Source) (d : Nat) :
    RuleAt (spec P d) (PCMPolynomialClock.spec d) false 0 := by
  refine ⟨by change 0+timerEnd d≤q P d;unfold q simO backO initO;omega,?_⟩
  intro s a w v hs ha hw hv
  simp [spec,action,timerEnd,hs,phase]

theorem init_at (P : Source) (d : Nat) :
    RuleAt (spec P d) PCMInitPacked.spec (swap d) (initO d) := by
  refine ⟨by change backO d≤q P d;unfold q simO;omega,?_⟩
  intro s a w v hs ha hw hv
  have h1:¬initO d+s < timerEnd d:=by unfold initO;omega
  have h0:¬initO d+s = timerEnd d:=by unfold initO;omega
  have h2:initO d+s < backO d:=by unfold backO;omega
  have h3:initO d+s-initO d=s:=by omega
  cases he:swap d <;> simp [spec,action,he,h1,h0,h2,h3,phase]

theorem back_at (P : Source) (d : Nat) :
    RuleAt (spec P d) PCMRewindTwin.spec (swap d) (backO d) := by
  refine ⟨by change simO d≤q P d;unfold q;omega,?_⟩
  intro s a w v hs ha hw hv
  have h1:¬backO d+s < timerEnd d:=by unfold backO initO;omega
  have h0:¬backO d+s = timerEnd d:=by unfold backO initO;omega
  have h2:¬backO d+s < backO d:=by omega
  have h3:backO d+s < simO d:=by unfold simO;omega
  have h4:backO d+s-backO d=s:=by omega
  cases he:swap d <;> simp [spec,action,he,h1,h0,h2,h3,h4,phase]

theorem sim_at (P : Source) (d : Nat) :
    RuleAt (spec P d) (PCMTimedSimulator.spec P) (swap d) (simO d) := by
  refine ⟨by change simO d+(PCMTimedSimulator.spec P).q≤q P d;exact Nat.le_refl _,?_⟩
  intro s a w v hs ha hw hv
  have h1:¬simO d+s < timerEnd d:=by unfold simO backO initO;omega
  have h0:¬simO d+s = timerEnd d:=by unfold simO backO initO;omega
  have h2:¬simO d+s < backO d:=by unfold simO;omega
  have h3:¬simO d+s < simO d:=by omega
  have h4:simO d+s-simO d=s:=by omega
  cases he:swap d <;> simp [spec,action,he,h1,h0,h2,h3,h4,phase]

theorem timer_lift (d T L : Nat) :
    lift false 0 T (PCMPolynomialClock.oriented d T (timerEnd d) 0 1 1 (tape T L) (tape T 0))=
      cfg2 (swap d) T (timerEnd d) 0 1 1 (tape T 0) (tape T L) := by
  by_cases he:d%2=0 <;> simp [swap,PCMPolynomialClock.oriented,he,PCMReuseTwin.lift,cfg2,cfg]

theorem erased_bottom (T : Nat) : tape T 0=PCMInitPacked.blankPack T 0 0 := by
  apply List.ext_getElem
  · simp [PCMRight.tape,PCMInitPacked.blankPack,zeroTape]
  · intro i hi hi'
    have ht:i≤T:=by simp [PCMRight.tape] at hi;omega
    have h:=PCMRight.tape_read T 0 i ht
    have he:=PCMInitPacked.zero_after T 0 0 i
    by_cases hz:i=0
    · subst i
      simp [PCMRight.tape,PCMInitPacked.blankPack,zeroTape]
    · have hd : 0 < i := by omega
      simp [PCMFiveSector.offset,hd] at he
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at h
      rw [List.getElem?_eq_getElem hi'] at he
      simp [hz] at h
      simp at he
      exact h.trans he.symm

theorem handoff (P : Source) (d T L : Nat) (F : Word) :
    step .decision (some (code (spec P d))) F
      (cfg2 (swap d) T (timerEnd d) 0 1 1 (tape T 0) (tape T L))=
      cfg2 (swap d) T (initO d+1) 0 0 1 (tape T 0) (tape T L) := by
  have hs:timerEnd d<(spec P d).q:=by change timerEnd d<q P d;unfold q simO backO initO;omega
  cases he:swap d <;> simp only [cfg2,Bool.false_eq_true,if_false,if_true]
  · rw [step_live _ _ _ _ _ _ _ _ _ hs (read_good _ _ (tape_good _ _)) (read_good _ _ (tape_good _ _))]
    simp [spec,action,he,moveHead,moveInput]
  · rw [step_live _ _ _ _ _ _ _ _ _ hs (read_good _ _ (tape_good _ _)) (read_good _ _ (tape_good _ _))]
    simp [spec,action,he,moveHead,moveInput]

theorem init_from_boundary (F : Word) (T L n : Nat) (hn:n≤5) (hT:L<T) :
    iter (step .decision (some (code PCMInitPacked.spec)) F)
      (cfg T (PCMInitPacked.base 0 0) 0 0 1 (tape T 0) (tape T L)) (n*(3*L+6))=
      cfg T (PCMInitPacked.base n 0) 0 (offset 0 L n) 1 (PCMInitPacked.blankPack T L n) (tape T L) := by
  induction n with
  | zero=>
    simp only [Nat.zero_mul,iter,offset,Nat.add_zero]
    have he:=erased_bottom T
    rw [he]
    rfl
  | succ n ih=>
    rw [Nat.succ_mul,iter_add,ih (by omega)]
    exact PCMInitPacked.stageRun _ _ _ _ (by omega) hT

theorem lift_state (M : Bool) (o T : Nat) (c : Config) :
    (lift M o T c).state=o+c.state := by cases M <;> rfl

theorem full_run (P : Source) (d : Nat) (F : Word) (T : Nat)
    (hT:offset 0 ((F.length+2)^d) 5≤T) :
    let b:=F.length+2
    let L:=b^d
    ∃ t c,t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 ∧
      iter (step .decision (some (code (spec P d))) F) (initial .decision (some (code (spec P d))) T) t=c ∧
      c.state=if (PCMSimulatedPrefix.srcRun P F L L).state==P.q then q P d else q P d+1 := by
  intro b L
  have hLT:L<T:=by change offset 0 L 5≤T at hT;unfold offset at hT;omega
  let A:=zeroTape T
  let E:=tape T 0
  let B:=tape T L
  let Z:=PCMInitPacked.blankPack T L 5
  let f:=step .decision (some (code (spec P d))) F
  let c0:=cfg T 0 0 0 0 A A
  have gA:Good A:=zero_good T
  have gB:Good B:=tape_good T L
  have gE:Good E:=tape_good T 0
  have gZ:Good Z:=PCMInitPacked.good _ _ _
  have htRun:PCMTwinEmbed.run (PCMPolynomialClock.spec d) F (cfg T 0 0 0 0 A A) (PCMPolynomialClock.elapsed b d)=
      PCMPolynomialClock.oriented d T (timerEnd d) 0 1 1 B E :=
    PCMPolynomialClock.allStages d d F T (by omega) hLT
  have htTerm:(PCMPolynomialClock.spec d).q≤
      (PCMTwinEmbed.run (PCMPolynomialClock.spec d) F (cfg T 0 0 0 0 A A) (PCMPolynomialClock.elapsed b d)).state := by
    rw [htRun]
    unfold PCMPolynomialClock.oriented
    split <;> exact Nat.le_refl _
  obtain ⟨t1,ht1,hr1⟩:=PCMReuseTwin.until_terminal (spec P d) (PCMPolynomialClock.spec d) false 0
    (timer_at P d) F T 0 0 0 0 A A gA gA (PCMPolynomialClock.elapsed b d) htTerm
  rw [htRun,timer_lift] at hr1
  have hiRun:PCMTwinEmbed.run PCMInitPacked.spec F (cfg T 1 0 0 1 E B) (15*L+30)=
      cfg T PCMInitPacked.spec.q 0 (offset 0 L 5) 1 Z B := by
    change iter (step .decision (some (code PCMInitPacked.spec)) F) (cfg T 1 0 0 1 E B) (15*L+30)=_
    simpa [PCMInitPacked.base,show 5*(3*L+6)=15*L+30 by omega] using init_from_boundary F T L 5 (by decide) hLT
  have pack:PCMFiveSector.Packed Z 0 L (fun _=>0) (fun _ _=>0):=(PCMInitPacked.five_init F T L hT).2
  have hiTerm:PCMInitPacked.spec.q≤(PCMTwinEmbed.run PCMInitPacked.spec F (cfg T 1 0 0 1 E B) (15*L+30)).state:=by
    rw [hiRun];exact Nat.le_refl _
  obtain ⟨t2,ht2,hr2⟩:=PCMReuseTwin.until_terminal (spec P d) PCMInitPacked.spec (swap d) (initO d)
    (init_at P d) F T 1 0 0 1 E B gE gB (15*L+30) hiTerm
  rw [hiRun,PCMReuseTwin.lift_cfg] at hr2
  have hbRun:PCMTwinEmbed.run PCMRewindTwin.spec F (cfg T 0 0 (offset 0 L 5) 1 Z B) (10*L+31)=
      cfg T PCMRewindTwin.spec.q 0 0 1 Z B:=PCMRewindTwin.rewind_all F T 0 L Z _ _ pack
  have hbTerm:PCMRewindTwin.spec.q≤(PCMTwinEmbed.run PCMRewindTwin.spec F
    (cfg T 0 0 (offset 0 L 5) 1 Z B) (10*L+31)).state:=by rw [hbRun];exact Nat.le_refl _
  obtain ⟨t3,ht3,hr3⟩:=PCMReuseTwin.until_terminal (spec P d) PCMRewindTwin.spec (swap d) (backO d)
    (back_at P d) F T 0 0 (offset 0 L 5) 1 Z B gZ gB (10*L+31) hbTerm
  rw [hbRun,PCMReuseTwin.lift_cfg] at hr3
  obtain ⟨t4,v,ht4,hr4,hv⟩:=PCMTimedSimulator.exact_stop P F T 0 L Z pack hLT
  have hterm:(PCMTimedSimulator.spec P).q≤(PCMTwinEmbed.run (PCMTimedSimulator.spec P) F
      (cfg T 0 0 0 1 Z B) t4).state:=by
    unfold PCMTwinEmbed.run
    rw [hr4,hv];split <;> omega
  obtain ⟨t5,ht5,hr5⟩:=PCMReuseTwin.until_terminal (spec P d) (PCMTimedSimulator.spec P) (swap d) (simO d)
    (sim_at P d) F T 0 0 0 1 Z B gZ gB t4 hterm
  unfold PCMTwinEmbed.run at hr5
  rw [hr4] at hr5
  have h1:iter f c0 (t1+1)=cfg2 (swap d) T (initO d+1) 0 0 1 E B:=by
    rw [iter]
    change iter f c0 t1=cfg2 (swap d) T (timerEnd d) 0 1 1 E B at hr1
    rw [hr1]
    exact handoff P d T L F
  have h12:iter f c0 (t1+1+t2)=cfg2 (swap d) T (backO d) 0 (offset 0 L 5) 1 Z B:=by
    rw [iter_add f c0 (t1+1) t2,h1]
    simpa [backO] using hr2
  have h123:iter f c0 (t1+1+t2+t3)=cfg2 (swap d) T (simO d) 0 0 1 Z B:=by
    rw [iter_add f c0 (t1+1+t2) t3,h12]
    simpa [simO] using hr3
  refine ⟨t1+1+t2+t3+t5,lift (swap d) (simO d) T v,by omega,?_,?_⟩
  · rw [initial_cfg]
    change iter f c0 _=_
    rw [iter_add f c0 (t1+1+t2+t3) t5,h123]
    simpa using hr5
  · rw [lift_state,hv]
    split <;> rfl

theorem clock_preserving (P : Source) (e : Nat) (F : Word) :
    decisionValue (PCMDecisionTwin.routine (spec P (e+1)) (2*(e+1)+12)) (mark F)=
      decisionValue (PCMFullClockWrapper.routine P e) (mark F) := by
  let d:=e+1
  let b:=F.length+2
  let L:=b^d
  let T:=b^(2*d+13)
  obtain ⟨hcap,hbound⟩:=PCMFullClockWrapper.wrapper_bound b d (by dsimp [b];omega)
  obtain ⟨t,c,ht,hr,hv⟩:=full_run P d F T hcap
  have htT:t≤T:=ht.trans hbound
  have hterm:(code (spec P d)).q≤c.state := by
    change q P d≤c.state;rw [hv];split <;> omega
  let f:=step .decision (some (code (spec P d))) F
  let c0:=initial .decision (some (code (spec P d))) T
  have hf:iter f c (T-t)=c:=by
    induction (T-t) with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hterm
  have hfull:iter f c0 T=c:=by
    rw [show T=t+(T-t) by omega,iter_add f c0 t (T-t)]
    change iter f (iter (step .decision (some (code (spec P d))) F) (initial .decision (some (code (spec P d))) T) t) (T-t)=_
    rw [hr];exact hf
  rw [iter_chain] at hfull
  have hp:=ATG.PaperII.Loader.serialize_exact .decision (code (spec P d)) (code_legal (spec P d))
  have hp' := ATG.PaperII.Loader.serialize_exact .decision (PCMDecisionFull.code P) (PCMDecisionFull.code_legal P)
  have hactual : actualLast .decision (PCMDecisionTwin.routine (spec P d) (2*d+12)).code (mark F) (PCMDecisionTwin.routine (spec P d) (2*d+12)).degree=
      some (code (spec P d),c) := by
    simp only [PCMDecisionTwin.routine,PCMEnum.Routine.degree,List.length_replicate,actualLast,hp,unmark_mark,Bind.bind,Option.bind]
    exact congrArg (fun v=>some (code (spec P d),v)) hfull
  have hsource : actualLast .decision (PCMFullClockWrapper.routine P e).code (mark F) (PCMFullClockWrapper.routine P e).degree=
      some (PCMDecisionFull.code P,PCMSimulatedPrefix.srcRun P F L L) := by
    simp only [PCMFullClockWrapper.routine,PCMEnum.Routine.degree,List.length_replicate,actualLast,hp',unmark_mark,Bind.bind,Option.bind]
    unfold PCMSimulatedPrefix.srcRun
    rw [iter_chain]
  unfold decisionValue
  rw [hactual,hsource]
  change (c.state==q P d)=((PCMSimulatedPrefix.srcRun P F L L).state==P.q)
  rw [hv]
  cases h:((PCMSimulatedPrefix.srcRun P F L L).state==P.q)
  · simp [beq_eq_false_iff_ne]
  · simp

#print axioms clock_preserving
#print axioms init_from_boundary
#print axioms full_run
#print axioms timer_lift
#print axioms handoff
end ATG.PaperII.PCMTwoClockWrapper
