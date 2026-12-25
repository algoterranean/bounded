import PaperIISourceRecursionPhysicalStep
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.SourceRecursionPhysical
open PaperI.Native SourceRecursionShift SourceRecursionVirtualRun
open PCMClockSplice (Good)
open PCMSimulatedPrefix (H D packed_congr)
open PCMFiveSector (Packed offset scanValue)
open PCMFiveWrites (heads vals editAll)
open PCMSourceSimulator (dest readBase rowId writes sourceRow)
open SourceVirtualPackedRelation (arbitrary_relation)
open PCMDecisionCounter (cfg)
open PCMCutoff (iter iter_add)

theorem packed_prefix (P:Search) (M:Bool) (F G:Word) (L ext T b n:Nat) (A:List Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (hn:n≤L)
    (pack:Packed A b L (H (startCfg M L ext F)) (D (startCfg M L ext F))):
    ∃ u B,u≤n*(40*L+152) ∧
      iter (step .decision (some (PCMDecisionCounter.code (PCMSourceSimulator.spec (spec P M)))) G)
        (cfg T 0 ext b A) u=cfg T (dest (spec P M) (vr P M F G L ext n).state) ext b B ∧
      Packed B b L (H (vr P M F G L ext n)) (D (vr P M F G L ext n)) := by
  induction n with
  | zero=>
    refine ⟨0,A,by simp,?_,pack⟩
    have h0:(startCfg M L ext F).state=0:=by cases M <;> rfl
    change cfg T 0 ext b A=cfg T (dest (spec P M) (startCfg M L ext F).state) ext b A
    rw [h0,dest,if_pos (spec P M).pos]
    rfl
  | succ n ih=>
    obtain ⟨u,B,hu,hr,hpack⟩:=ih (by omega)
    let c:=vr P M F G L ext n
    let c':=vr P M F G L ext (n+1)
    by_cases hs:c.state<(spec P M).q
    · obtain ⟨v,C,hv,hV,hp⟩:=packed_step (spec P M) G L T ext b c c' B
        (virtual_shape _ _ _ _ _ _ _ hL he (by omega)) (virtual_shape _ _ _ _ _ _ _ hL he (by omega))
        he hs rfl hpack
      refine ⟨u+v,C,?_,?_,hp⟩
      · rw [Nat.succ_mul];omega
      · rw [iter_add,hr];exact hV
    · have heq:c'=c:=terminal_frozen (by exact Nat.le_of_not_gt hs)
      refine ⟨u,B,by rw [Nat.succ_mul];omega,?_,?_⟩
      · change _=cfg T (dest (spec P M) c'.state) ext b B
        rw [heq];exact hr
      · change Packed B b L (H c') (D c')
        rw [heq];exact hpack

/-- Actual Ready condition for either alternating input role; all
virtual heads are zero at this start point and output role is blank. -/
def Ready (M:Bool) (A:List Nat) (b L ext:Nat) (F:Word):Prop :=
  Packed A b L (H (startCfg M L ext F)) (D (startCfg M L ext F))

theorem start_heads (M:Bool) (L ext:Nat) (F:Word) (i:Nat) (hi:i<5):
    H (startCfg M L ext F) i=0 := by
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  cases M <;> rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem inputTape_nil (L:Nat):SourceVirtualInput.inputTape L ([]:Word)=PCMClockSplice.zeroTape L := by
  simp [SourceVirtualInput.inputTape,PCMClockSplice.zeroTape,List.replicate_succ]

/-- After any actual completed role-swapped source call, a real
role-sensitive packed reset converts the genuine shifted append-output
into next Ready, without copying or externally supplying its value. -/
theorem handoff (P:Search) (M:Bool) (F G Y:Word) (L ext T b t:Nat) (A:List Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (ht:t<L)
    (hs:(PCMSearchBuffer.srun P F L t).state=P.q)
    (hy:(PCMSearchBuffer.srun P F L t).output=Y)
    (hR:Ready M A b L ext F):
    ∃ u B C,u≤(t+1)*(40*L+152) ∧
      iter (step .decision (some (PCMDecisionCounter.code (PCMSourceSimulator.spec (spec P M)))) G)
        (cfg T 0 ext b A) u=cfg T (PCMSourceSimulator.spec (spec P M)).q ext b B ∧
      iter (step .decision (some (PCMDecisionCounter.code (SourceRecursionReset.resetSpec M))) G)
        (cfg T 0 ext b B) (20*L+56)=cfg T (SourceRecursionReset.resetSpec M).q ext b C ∧
      Ready (!M) C b L ext Y := by
  obtain ⟨u,B,hu,hr,hpack⟩:=packed_prefix P M F G L ext T b (t+1) A hL he (by omega) hR
  let v:=PCMSearchBuffer.srun P F L t
  let c:=vr P M F G L ext (t+1)
  have hv:=virtual_output P M F G L ext t hL he ht
  change c.state=v.state+1 ∧ c.inputHead=ext ∧
    c.workCells.getD (if M then 2 else 4) []=SourceVirtualInput.inputTape L v.output ∧
    c.workCells.getD (if M then 4 else 2) []=SourceVirtualInput.inputTape L F ∧
    c.workCells.getD 3 []=SourceVirtualInput.originTape L at hv
  obtain ⟨hs',he',hy',hf',hz'⟩:=hv
  rw [hs] at hs'
  rw [hy] at hy'
  have hdest:dest (spec P M) c.state=(PCMSourceSimulator.spec (spec P M)).q:=by
    rw [hs']
    change dest (spec P M) (P.q+1)=PCMSourceSimulator.q (spec P M)
    simp [dest,spec]
  change iter _ _ u=cfg T (dest (spec P M) c.state) ext b B at hr
  rw [hdest] at hr
  obtain ⟨hReset,hNext⟩:=SourceRecursionReset.complete M G T ext b L B (H c) (D c) hpack he
  refine ⟨u,B,SourceRecursionReset.reset M B b L 5,hu,hr,hReset,?_⟩
  unfold Ready
  apply packed_congr hNext
  · intro i hi
    rw [start_heads _ _ _ _ _ hi]
  · intro i hi j hj
    have hc:i=0∨i=1∨i=2∨i=3∨i=4:=by omega
    cases M <;> rcases hc with rfl|rfl|rfl|rfl|rfl <;>
      simp [SourceRecursionReset.clearSlot,D,startCfg,physicalCfg,inputTape_nil,PCMDecisionFull.cfg] at hy' hz' ⊢
    all_goals first | rw [hy'] | rw [hz'] | simp [PCMClockSplice.zeroTape,SourceVirtualInput.originTape]
    all_goals simp [List.getD_eq_getElem?_getD]
end ATG.PaperII.SourceRecursionPhysical
#print axioms ATG.PaperII.SourceRecursionPhysical.packed_prefix
#print axioms ATG.PaperII.SourceRecursionPhysical.start_heads
#print axioms ATG.PaperII.SourceRecursionPhysical.inputTape_nil
#print axioms ATG.PaperII.SourceRecursionPhysical.handoff
