import PaperIIPCMSearchBuffer

/-! Strong exact stopped source simulation, retaining the ACTUAL packed
work state rather than only final Boolean control. Includes timeout:
the actual prefix is preserved, but the external verdict is reject.
This does not emit any source search output before source acceptance. -/
namespace ATG.PaperII.PCMClockedPackedOutput
open PaperI.Native PCMDecisionTwin PCMVirtualSector
open PCMFiveSector (Packed offset)
open PCMClockSplice (Good zeroTape zero_good tape_good)
open PCMSimulatedPrefix (H D srcRun)
open PCMSourceSimulator (Source dest readBase)
open PCMRight (tape)
open PCMCutoff (iter iter_add)
open PCMTwoClockWrapper (timerEnd initO backO simO swap q spec)
open PCMReuseTwin (cfg2 lift)

theorem exact_stop_packed (P : Source) (F : Word) (T b L : Nat) (A : List Nat)
    (pack:Packed A b L (fun _=>0) (fun _ _=>0)) (hT:L<T) :
    let c:=srcRun P F L L
    let s:=if c.state==P.q then (PCMTimedSimulator.spec P).q else (PCMTimedSimulator.spec P).q+1
    ∃ t k B,t≤L*(40*L+152)+1 ∧
      iter (step .decision (some (code (PCMTimedSimulator.spec P))) F) (cfg T 0 0 b 1 A (tape T L)) t=
        cfg T s c.inputHead b k B (tape T L) ∧
      Packed B b L (H c) (D c) := by
  intro c s
  obtain ⟨u,k,B,hu,hr,hpack,hk⟩:=PCMTimedSimulator.clocked_prefix P F T b L L A pack hT (by omega)
  change Packed B b L (H c) (D c) at hpack
  by_cases hs:c.state<P.q
  · have hq:dest P c.state<(PCMTimedSimulator.spec P).q:=by
      rw [dest,if_pos hs]
      change readBase c.state<PCMSourceSimulator.q P
      unfold PCMSourceSimulator.q PCMSourceSimulator.rowBase PCMSourceSimulator.limit readBase PCMSourceSimulator.readWidth PCMFiveSector.q PCMSourceSimulator.rowWidth
      omega
    obtain ⟨v,x,k1,l,m,n,p,A1,B1,C1,E1,G1,he,hs',hx,rest⟩:=PCMSimulatedPrefix.shape P F L L
    have hh:c.inputHead≤F.length+1:=by change (srcRun P F L L).inputHead≤F.length+1;rw [he];exact hx
    have hS:s=(PCMTimedSimulator.spec P).q+1:=by
      have hb:(c.state==P.q)=false:=beq_eq_false_iff_ne.mpr (by omega)
      dsimp [s];rw [hb];rfl
    refine ⟨u+1,L+1,B,by omega,?_,hpack⟩
    rw [hS,iter,hr,hk hs]
    exact PCMTimedSimulator.timeout P F T L (dest P c.state) c.inputHead b B hq hT hh (hpack 0 (by decide)).good
  · have hS:s=dest P c.state:=by
      dsimp [s]
      simp [dest,hs,PCMTimedSimulator.spec,PCMSourceSimulator.spec,beq_iff_eq]
    exact ⟨u,k,B,by omega,by rw [hS];exact hr,hpack⟩

theorem full_run_packed (P : Source) (d : Nat) (F : Word) (T : Nat)
    (hT:offset 0 ((F.length+2)^d) 5≤T) :
    let b:=F.length+2
    let L:=b^d
    let c:=srcRun P F L L
    let s:=if c.state==P.q then q P d else q P d+1
    ∃ t k B,t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1 ∧
      iter (step .decision (some (code (spec P d))) F) (initial .decision (some (code (spec P d))) T) t=
        cfg2 (swap d) T s c.inputHead 0 k B (tape T L) ∧
      Packed B 0 L (H c) (D c) := by
  intro b L c s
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
    (PCMTwoClockWrapper.timer_at P d) F T 0 0 0 0 A A gA gA (PCMPolynomialClock.elapsed b d) htTerm
  rw [htRun,PCMTwoClockWrapper.timer_lift] at hr1
  have hiRun:PCMTwinEmbed.run PCMInitPacked.spec F (cfg T 1 0 0 1 E B) (15*L+30)=
      cfg T PCMInitPacked.spec.q 0 (offset 0 L 5) 1 Z B := by
    change iter (step .decision (some (code PCMInitPacked.spec)) F) (cfg T 1 0 0 1 E B) (15*L+30)=_
    simpa [PCMInitPacked.base,show 5*(3*L+6)=15*L+30 by omega] using PCMTwoClockWrapper.init_from_boundary F T L 5 (by decide) hLT
  have pack:Packed Z 0 L (fun _=>0) (fun _ _=>0):=(PCMInitPacked.five_init F T L hT).2
  have hiTerm:PCMInitPacked.spec.q≤(PCMTwinEmbed.run PCMInitPacked.spec F (cfg T 1 0 0 1 E B) (15*L+30)).state:=by
    rw [hiRun];exact Nat.le_refl _
  obtain ⟨t2,ht2,hr2⟩:=PCMReuseTwin.until_terminal (spec P d) PCMInitPacked.spec (swap d) (initO d)
    (PCMTwoClockWrapper.init_at P d) F T 1 0 0 1 E B gE gB (15*L+30) hiTerm
  rw [hiRun,PCMReuseTwin.lift_cfg] at hr2
  have hbRun:PCMTwinEmbed.run PCMRewindTwin.spec F (cfg T 0 0 (offset 0 L 5) 1 Z B) (10*L+31)=
      cfg T PCMRewindTwin.spec.q 0 0 1 Z B:=PCMRewindTwin.rewind_all F T 0 L Z _ _ pack
  have hbTerm:PCMRewindTwin.spec.q≤(PCMTwinEmbed.run PCMRewindTwin.spec F
    (cfg T 0 0 (offset 0 L 5) 1 Z B) (10*L+31)).state:=by rw [hbRun];exact Nat.le_refl _
  obtain ⟨t3,ht3,hr3⟩:=PCMReuseTwin.until_terminal (spec P d) PCMRewindTwin.spec (swap d) (backO d)
    (PCMTwoClockWrapper.back_at P d) F T 0 0 (offset 0 L 5) 1 Z B gZ gB (10*L+31) hbTerm
  rw [hbRun,PCMReuseTwin.lift_cfg] at hr3
  obtain ⟨t4,k,C,ht4,hr4,hpack⟩:=exact_stop_packed P F T 0 L Z pack hLT
  let s4:=if c.state==P.q then (PCMTimedSimulator.spec P).q else (PCMTimedSimulator.spec P).q+1
  change iter (step .decision (some (code (PCMTimedSimulator.spec P))) F) (cfg T 0 0 0 1 Z B) t4=
    cfg T s4 c.inputHead 0 k C B at hr4
  have hterm:(PCMTimedSimulator.spec P).q≤(PCMTwinEmbed.run (PCMTimedSimulator.spec P) F
      (cfg T 0 0 0 1 Z B) t4).state:=by
    unfold PCMTwinEmbed.run
    rw [hr4]
    change (PCMTimedSimulator.spec P).q≤s4
    unfold s4;split <;> omega
  obtain ⟨t5,ht5,hr5⟩:=PCMReuseTwin.until_terminal (spec P d) (PCMTimedSimulator.spec P) (swap d) (simO d)
    (PCMTwoClockWrapper.sim_at P d) F T 0 0 0 1 Z B gZ gB t4 hterm
  unfold PCMTwinEmbed.run at hr5
  rw [hr4,PCMReuseTwin.lift_cfg] at hr5
  have h1:iter f c0 (t1+1)=cfg2 (swap d) T (initO d+1) 0 0 1 E B:=by
    rw [iter]
    change iter f c0 t1=cfg2 (swap d) T (timerEnd d) 0 1 1 E B at hr1
    rw [hr1]
    exact PCMTwoClockWrapper.handoff P d T L F
  have h12:iter f c0 (t1+1+t2)=cfg2 (swap d) T (backO d) 0 (offset 0 L 5) 1 Z B:=by
    rw [iter_add f c0 (t1+1) t2,h1]
    simpa [backO] using hr2
  have h123:iter f c0 (t1+1+t2+t3)=cfg2 (swap d) T (simO d) 0 0 1 Z B:=by
    rw [iter_add f c0 (t1+1+t2) t3,h12]
    simpa [simO] using hr3
  refine ⟨t1+1+t2+t3+t5,k,C,by omega,?_,hpack⟩
  rw [initial_cfg]
  change iter f c0 _=_
  rw [iter_add f c0 (t1+1+t2+t3) t5,h123]
  change iter f (cfg2 (swap d) T (simO d) 0 0 1 Z B) t5=cfg2 (swap d) T s c.inputHead 0 k C B
  have h5:iter f (cfg2 (swap d) T (simO d) 0 0 1 Z B) t5=cfg2 (swap d) T (simO d+s4) c.inputHead 0 k C B:=by simpa only [Nat.add_zero] using hr5
  rw [h5]
  have hS:simO d+s4=s:=by dsimp [s,s4];unfold q;split <;> omega
  rw [hS]

#print axioms exact_stop_packed
#print axioms full_run_packed
end ATG.PaperII.PCMClockedPackedOutput
