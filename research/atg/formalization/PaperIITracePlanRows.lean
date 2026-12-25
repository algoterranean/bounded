import PaperIITracePlan
/-! Actual decision/search row transitions within the complete dispatched
machine, preserving physical clock, packed source and appended prefix. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TracePlanRows
open PaperI.Native PCMSearchTwin TraceDispatch
open PCMNativePhaseList (offset)
open PCMClockSplice (Good)
open PCMSearchPhase (run cfg2)
open PCMCutoff (iter)
open TracePlan (plan rowPhases)
open PCMFiveSector (Packed)
open PCMSimulatedPrefix (H D)
open ProducerTraceLayout (rowBits)
open PCMSearchBuffer (lift)

theorem rowTransfer (p:Plan) (i:Nat) (hi:i<p.P.q+2) (X:Word) (T h l n:Nat)
    (A B:List Nat) (out out':Word) (gA:Good A) (gB:Good B)
    (hr:run (p.row i) X (cfg2 p.M T 0 h 0 l A B out) n=cfg2 p.M T p.W h 0 l A B out'):
    ∃ t≤n,iter (step .search (some (code (spec p))) X)
      (cfg2 p.M T (start p i) h 0 l A B out) t=
      cfg2 p.M T (start p i+p.W) h 0 l A B out' := by
  have ht:(p.row i).q≤(run (p.row i) X (cfg2 p.M T 0 h 0 l A B out) n).state:=by
    rw [p.row_width,hr];cases p.M <;> rfl
  cases hm:p.M
  · simp only [cfg2,hm,Bool.false_eq_true,if_false] at hr ht ⊢
    obtain ⟨t,ht',he⟩:=PCMSearchPhase.until_terminal (spec p) (p.row i) false (start p i) (row_at p i hi)
      X T 0 h 0 l A B out gA gB n ht
    rw [hr,PCMSearchPhase.lift_cfg] at he
    exact ⟨t,ht',by simpa [cfg2] using he⟩
  · simp only [cfg2,hm,if_true] at hr ht ⊢
    obtain ⟨t,ht',he⟩:=PCMSearchPhase.until_terminal (spec p) (p.row i) false (start p i) (row_at p i hi)
      X T 0 h l 0 B A out gB gA n ht
    rw [hr,PCMSearchPhase.lift_cfg] at he
    exact ⟨t,ht',by simpa [cfg2] using he⟩

theorem decisionRow (P:PCMDecisionFull.Spec) (d:Nat) (X:Word) (T L l:Nat)
    (A B:List Nat) (c:Config) (out:Word)
    (hs:c.state<P.q+2) (hh:c.inputHead≤X.length+1) (gB:Good B)
    (pack:Packed A 0 L (H c) (D c))
    (scratch:TraceInputHead.Scratch A (PCMFiveSector.offset 0 L 5) (X.length+1))
    (hheads:c.workHeads.length=5) (hcells:c.workCells.length=5) (hL:∀ xs∈c.workCells,xs.length=L+1):
    let p:=plan .decision P d
    ∃ t≤P.q+2*X.length+65*L+182,
      iter (step .search (some (code (spec p))) X)
      (cfg2 p.M T (start p c.state) c.inputHead 0 l A B out) t=
      cfg2 p.M T (start p c.state+p.W) c.inputHead 0 l A B
        (out++rowBits (encodeWire .decision P.q X.length L c)) := by
  intro p
  let ps:=rowPhases .decision P.q c.state p.M
  let o:=out++rowBits (encodeWire .decision P.q X.length L c)
  obtain ⟨n,hn,hr⟩:=TraceDecisionRow.decisionRow [] [] P.q p.M X T L l A B c out hh gB pack scratch hheads hcells hL
  have hr':run (PCMNativePhaseList.spec ps) X (cfg2 p.M T 0 c.inputHead 0 l A B out) n=
      cfg2 p.M T (offset ps) c.inputHead 0 l A B o:=by simpa [ps,rowPhases,o,run,offset] using hr
  have h':=TraceRowRegion.endpoint ps (TracePlan.row_nonempty _ _ _ _) p.M X T c.inputHead 0 l n c.inputHead 0 l
    A B A B out o (pack 0 (by decide)).good gB hr'
  have hW:offset ps=p.W:=TracePlan.row_width _ _ _ _
  have h'':run (p.row c.state) X (cfg2 p.M T 0 c.inputHead 0 l A B out) n=
      cfg2 p.M T p.W c.inputHead 0 l A B o:=by rw [←hW];exact h'
  obtain ⟨t,ht,hRun⟩:=rowTransfer p c.state hs X T c.inputHead l n A B out o (pack 0 (by decide)).good gB h''
  exact ⟨t,ht.trans hn,hRun⟩

theorem searchRow (P:PCMSearchTwin.Spec) (d:Nat) (X:Word) (T L l:Nat)
    (A B:List Nat) (s h k j:Nat) (U V:List Nat) (Y out:Word)
    (hs:s<P.q+2) (hh:h≤X.length+1) (gB:Good B)
    (pack:Packed A 0 L (H (lift L (cfg L s h k j U V Y))) (D (lift L (cfg L s h k j U V Y))))
    (scratch:TraceInputHead.Scratch A (PCMFiveSector.offset 0 L 5) (X.length+1))
    (hU:U.length=L+1) (hV:V.length=L+1) (hY:Y.length≤L):
    let p:=plan .search (PCMSearchBuffer.spec P) d
    ∃ t≤P.q+2*X.length+62*L+190,
      iter (step .search (some (code (spec p))) X)
      (cfg2 p.M T (start p s) h 0 l A B out) t=
      cfg2 p.M T (start p s+p.W) h 0 l A B
        (out++rowBits (encodeWire .search P.q X.length L (cfg L s h k j U V Y))) := by
  intro p
  let ps:=rowPhases .search P.q s p.M
  let o:=out++rowBits (encodeWire .search P.q X.length L (cfg L s h k j U V Y))
  obtain ⟨n,hn,hr⟩:=TraceSearchRow.searchRow [] [] P.q p.M X T L l A B s h k j U V Y out hh gB pack scratch hU hV hY
  have hr':run (PCMNativePhaseList.spec ps) X (cfg2 p.M T 0 h 0 l A B out) n=
      cfg2 p.M T (offset ps) h 0 l A B o:=by simpa [ps,rowPhases,o,run,offset] using hr
  have h':=TraceRowRegion.endpoint ps (TracePlan.row_nonempty _ _ _ _) p.M X T h 0 l n h 0 l
    A B A B out o (pack 0 (by decide)).good gB hr'
  have hW:offset ps=p.W:=TracePlan.row_width _ _ _ _
  have h'':run (p.row s) X (cfg2 p.M T 0 h 0 l A B out) n=
      cfg2 p.M T p.W h 0 l A B o:=by rw [←hW];exact h'
  obtain ⟨t,ht,hRun⟩:=rowTransfer p s hs X T h l n A B out o (pack 0 (by decide)).good gB h''
  exact ⟨t,ht.trans hn,hRun⟩
#print axioms rowTransfer
#print axioms decisionRow
#print axioms searchRow
end ATG.PaperII.TracePlanRows
