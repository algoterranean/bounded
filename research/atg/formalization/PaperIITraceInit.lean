import PaperIITraceSearchRow
/-! Genuine clock and blank packed initialization, stopping before any
source transition. The unused tail beyond five sectors is physically
blank, supplying scratch space for exact input-head wire emission. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TraceInit
open PaperI.Native PCMDecisionTwin
open PCMTwoClockWrapper (timerEnd initO backO simO swap phase LegalAction phase_legal)
open PCMClockSplice (Good zeroTape zero_good tape_good read_good)
open PCMRight (tape)
open PCMFiveSector (offset Packed)
open PCMReuseTwin (cfg2 lift RuleAt)
open PCMCutoff (iter iter_add)
abbrev Source:=PCMDecisionFull.Spec

def spec (P:Source) (d:Nat):Spec where
  q:=simO d
  action:=PCMTwoClockWrapper.action P d
  pos:=by unfold simO backO initO;omega
  legal:=by
    intro s a w v hs ha hw hv
    change LegalAction (simO d) (PCMTwoClockWrapper.action P d s a w v)
    unfold PCMTwoClockWrapper.action
    split
    · rename_i h
      exact phase_legal _ _ _ _ _ _ _ _ (by change 0+timerEnd d≤simO d;unfold simO backO initO;omega) h ha hw hv
    · split
      · have hq:initO d≤simO d:=by unfold simO backO;omega
        split <;> simp [LegalAction,hw,hv] <;> omega
      · split
        · rename_i h1 h2 h3
          exact phase_legal _ _ _ _ _ _ _ _ (by change backO d≤simO d;unfold simO;omega)
            (by unfold backO at h3;unfold initO at *;omega) ha hw hv
        · exact phase_legal _ _ _ _ _ _ _ _ (by change simO d≤simO d;omega)
            (by unfold simO at hs;omega) ha hw hv

theorem timer_at (P:Source) (d:Nat):RuleAt (spec P d) (PCMPolynomialClock.spec d) false 0 := by
  refine ⟨by change 0+timerEnd d≤simO d;unfold simO backO initO;omega,?_⟩
  exact (PCMTwoClockWrapper.timer_at P d).2

theorem init_at (P:Source) (d:Nat):RuleAt (spec P d) PCMInitPacked.spec (swap d) (initO d) := by
  refine ⟨by change backO d≤simO d;unfold simO;omega,?_⟩
  exact (PCMTwoClockWrapper.init_at P d).2

theorem back_at (P:Source) (d:Nat):RuleAt (spec P d) PCMRewindTwin.spec (swap d) (backO d) := by
  refine ⟨by change simO d≤simO d;omega,?_⟩
  exact (PCMTwoClockWrapper.back_at P d).2

theorem handoff (P:Source) (d T L:Nat) (X:Word) :
    step .decision (some (code (spec P d))) X (cfg2 (swap d) T (timerEnd d) 0 1 1 (tape T 0) (tape T L))=
    cfg2 (swap d) T (initO d+1) 0 0 1 (tape T 0) (tape T L) := by
  have hs:timerEnd d<(spec P d).q:=by change timerEnd d<simO d;unfold simO backO initO;omega
  cases he:swap d <;> simp only [cfg2,Bool.false_eq_true,if_false,if_true]
  · rw [step_live _ _ _ _ _ _ _ _ _ hs (read_good _ _ (tape_good _ _)) (read_good _ _ (tape_good _ _))]
    simp [spec,PCMTwoClockWrapper.action,he,moveHead,moveInput]
  · rw [step_live _ _ _ _ _ _ _ _ _ hs (read_good _ _ (tape_good _ _)) (read_good _ _ (tape_good _ _))]
    simp [spec,PCMTwoClockWrapper.action,he,moveHead,moveInput]

theorem initScratch (T L N:Nat) (hT:offset 0 L 5≤T):
    TraceInputHead.Scratch (PCMInitPacked.blankPack T L 5) (offset 0 L 5) N := by
  refine ⟨PCMInitPacked.boundary _ _ _ hT,?_,PCMInitPacked.good _ _ _⟩
  intro j hj hN
  rw [PCMInitPacked.zero_after _ _ _ _ (by omega)]
  decide

theorem run_init (P:Source) (d:Nat) (X:Word) (T:Nat)
    (hT:offset 0 ((X.length+2)^d) 5≤T):
    let b:=X.length+2
    let L:=b^d
    ∃ t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31),
      iter (step .decision (some (code (spec P d))) X)
        (cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) t=
      cfg2 (swap d) T (simO d) 0 0 1 (PCMInitPacked.blankPack T L 5) (tape T L) := by
  intro b L
  have hLT:L<T:=by change offset 0 L 5≤T at hT;unfold offset at hT;omega
  let A:=zeroTape T
  let E:=tape T 0
  let B:=tape T L
  let Z:=PCMInitPacked.blankPack T L 5
  let f:=step .decision (some (code (spec P d))) X
  let c0:=cfg T 0 0 0 0 A A
  have gA:Good A:=zero_good T
  have gB:Good B:=tape_good T L
  have gE:Good E:=tape_good T 0
  have gZ:Good Z:=PCMInitPacked.good _ _ _
  have htRun:PCMTwinEmbed.run (PCMPolynomialClock.spec d) X (cfg T 0 0 0 0 A A) (PCMPolynomialClock.elapsed b d)=
      PCMPolynomialClock.oriented d T (timerEnd d) 0 1 1 B E :=
    PCMPolynomialClock.allStages d d X T (by omega) hLT
  have htTerm:(PCMPolynomialClock.spec d).q≤
      (PCMTwinEmbed.run (PCMPolynomialClock.spec d) X (cfg T 0 0 0 0 A A) (PCMPolynomialClock.elapsed b d)).state := by
    rw [htRun]
    unfold PCMPolynomialClock.oriented
    split <;> exact Nat.le_refl _
  obtain ⟨t1,ht1,hr1⟩:=PCMReuseTwin.until_terminal (spec P d) (PCMPolynomialClock.spec d) false 0
    (timer_at P d) X T 0 0 0 0 A A gA gA (PCMPolynomialClock.elapsed b d) htTerm
  rw [htRun,PCMTwoClockWrapper.timer_lift] at hr1
  have hiRun:PCMTwinEmbed.run PCMInitPacked.spec X (cfg T 1 0 0 1 E B) (15*L+30)=
      cfg T PCMInitPacked.spec.q 0 (offset 0 L 5) 1 Z B := by
    change iter (step .decision (some (code PCMInitPacked.spec)) X) (cfg T 1 0 0 1 E B) (15*L+30)=_
    simpa [PCMInitPacked.base,show 5*(3*L+6)=15*L+30 by omega] using PCMTwoClockWrapper.init_from_boundary X T L 5 (by decide) hLT
  have pack:Packed Z 0 L (fun _=>0) (fun _ _=>0):=(PCMInitPacked.five_init X T L hT).2
  have hiTerm:PCMInitPacked.spec.q≤(PCMTwinEmbed.run PCMInitPacked.spec X (cfg T 1 0 0 1 E B) (15*L+30)).state:=by
    rw [hiRun];exact Nat.le_refl _
  obtain ⟨t2,ht2,hr2⟩:=PCMReuseTwin.until_terminal (spec P d) PCMInitPacked.spec (swap d) (initO d)
    (init_at P d) X T 1 0 0 1 E B gE gB (15*L+30) hiTerm
  rw [hiRun,PCMReuseTwin.lift_cfg] at hr2
  have hbRun:PCMTwinEmbed.run PCMRewindTwin.spec X (cfg T 0 0 (offset 0 L 5) 1 Z B) (10*L+31)=
      cfg T PCMRewindTwin.spec.q 0 0 1 Z B:=PCMRewindTwin.rewind_all X T 0 L Z _ _ pack
  have hbTerm:PCMRewindTwin.spec.q≤(PCMTwinEmbed.run PCMRewindTwin.spec X
    (cfg T 0 0 (offset 0 L 5) 1 Z B) (10*L+31)).state:=by rw [hbRun];exact Nat.le_refl _
  obtain ⟨t3,ht3,hr3⟩:=PCMReuseTwin.until_terminal (spec P d) PCMRewindTwin.spec (swap d) (backO d)
    (back_at P d) X T 0 0 (offset 0 L 5) 1 Z B gZ gB (10*L+31) hbTerm
  rw [hbRun,PCMReuseTwin.lift_cfg] at hr3
  have h1:iter f c0 (t1+1)=cfg2 (swap d) T (initO d+1) 0 0 1 E B:=by
    rw [iter]
    change iter f c0 t1=cfg2 (swap d) T (timerEnd d) 0 1 1 E B at hr1
    rw [hr1]
    exact handoff P d T L X
  have h12:iter f c0 (t1+1+t2)=cfg2 (swap d) T (backO d) 0 (offset 0 L 5) 1 Z B:=by
    rw [iter_add f c0 (t1+1) t2,h1]
    simpa [backO] using hr2
  have h123:iter f c0 (t1+1+t2+t3)=cfg2 (swap d) T (simO d) 0 0 1 Z B:=by
    rw [iter_add f c0 (t1+1+t2) t3,h12]
    simpa [simO] using hr3
  exact ⟨t1+1+t2+t3,by omega,h123⟩
#print axioms timer_at
#print axioms init_at
#print axioms back_at
#print axioms handoff
#print axioms initScratch
#print axioms run_init
end ATG.PaperII.TraceInit
