import PaperIITraceDispatch
/-! Instantiate the finite dispatch table with the actual decision and
search wire-row programs. The uniform row-region width is proved from
the literal fixed-width state onehot header, not assumed. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TracePlan
open PaperI.Native PCMSearchTwin TraceDispatch
open PCMNativePhaseList (Phase offset offset_append)
open PCMClockSplice (Good zeroTape zero_good tape_good)
open PCMSearchPhase (run cfg2)
open PCMCutoff (iter iter_add)
open TraceRowRegion (short)
open PCMTwoClockWrapper (simO swap)

def rowPhases (k:Kind) (q s:Nat) (M:Bool):List Phase:=
  if k=.decision then TraceDecisionRow.phases q s M else TraceSearchRow.phases q s M

theorem row_nonempty (k:Kind) (q s:Nat) (M:Bool):rowPhases k q s M≠[] := by
  cases k <;> simp [rowPhases,TraceDecisionRow.phases,TraceSearchRow.phases,TraceRowPrefix.phases]

theorem prefix_width (q s:Nat) (M:Bool):
    offset (TraceRowPrefix.phases q s M)=offset (TraceRowPrefix.phases q 0 M):=by
  simp only [TraceRowPrefix.phases,offset_append,offset,TraceRowHelpers.constPhase,TraceRowHelpers.constSpec,oneHot_length]

theorem row_width (k:Kind) (q s:Nat) (M:Bool):
    offset (rowPhases k q s M)=offset (rowPhases k q 0 M):=by
  cases k <;> simp [rowPhases,TraceDecisionRow.phases,TraceSearchRow.phases,offset_append,prefix_width]

def plan (k:Kind) (P:PCMDecisionFull.Spec) (d:Nat):Plan where
  P:=P
  init:=PCMCompositionPhases.silentTwin (TraceInit.spec P d)
  row:=fun s=>short (rowPhases k P.q s (swap d)) (row_nonempty _ _ _ _)
  W:=offset (rowPhases k P.q 0 (swap d))
  row_width:=fun s=>row_width _ _ _ _
  M:=swap d

theorem initial_run (k:Kind) (P:PCMDecisionFull.Spec) (d:Nat) (X:Word) (T:Nat)
    (hT:PCMFiveSector.offset 0 ((X.length+2)^d) 5≤T):
    let b:=X.length+2
    let L:=b^d
    let p:=plan k P d
    ∃ t≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31),
      iter (step .search (some (code (spec p))) X)
        (initial .search (some (code (spec p))) T) t=
      cfg2 p.M T (start p 0) 0 0 1 (PCMInitPacked.blankPack T L 5) (PCMRight.tape T L) [] := by
  intro b L p
  obtain ⟨u,hu,hU⟩:=TraceInit.run_init P d X T hT
  let I:=p.init
  let Z:=PCMInitPacked.blankPack T L 5
  let B:=PCMRight.tape T L
  have hRun:=PCMCompositionPhases.twinRun (TraceInit.spec P d) X T 0 0 0 0 u (zeroTape T) (zeroTape T) [] (zero_good _) (zero_good _)
  unfold PCMTwinEmbed.run at hRun
  rw [hU] at hRun
  have hR:run I X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) u=
        cfg2 p.M T I.q 0 0 1 Z B []:=by
    cases hm:swap d <;> simpa [I,p,plan,TraceInit.spec,PCMReuseTwin.cfg2,PCMCompositionPhases.liftTwin_cfg,cfg2,hm] using hRun
  have hterm:I.q≤(run I X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) u).state:=by rw [hR];cases p.M <;> rfl
  obtain ⟨t,ht,hr⟩:=PCMSearchPhase.until_terminal (spec p) I false 0 (init_at p) X T 0 0 0 0
    (zeroTape T) (zeroTape T) [] (zero_good _) (zero_good _) u hterm
  rw [hR] at hr
  refine ⟨t,ht.trans hu,?_⟩
  rw [PCMSearchTwin.initial_cfg]
  cases hm:p.M <;> simpa [cfg2,PCMSearchPhase.lift_cfg,hm,start,I] using hr

#print axioms row_nonempty
#print axioms prefix_width
#print axioms row_width
#print axioms initial_run
end ATG.PaperII.TracePlan
