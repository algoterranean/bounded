import PaperIIProducerAssembly
/-! The exact existing native alternating unary clock is executed to its
actual fixed-degree terminal; the physical unary tape is then genuinely
drained as output bits. This represents the exact time field of a fixed
certificate, not merely its polynomial length bound. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.ProducerPower
open PaperI.Native PCMSearchTwin PCMKernelClosure
open PCMClockSplice (zeroTape zero_good tape_good)
open PCMNormalizeSearch (TotalRaw baseRun)
open PCMSearchPhase (run cfg2)
open PCMNativePhaseList (Phase offset spec transfer)
open PCMCutoff (iter iter_add)
open PCMRight (tape tape_read)
open PCMPolynomialClock (elapsed)

def drainSpec:PCMSearchTwin.Spec where
  q:=1
  action _ _ w v:=if w=1 then ⟨0,1,w,2,v,1,2⟩ else ⟨1,1,w,1,v,1,2⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;split <;> simp [hw,hv]

theorem drainPrefix (X:Word) (T L j:Nat) (B:List Nat) (hB:PCMClockSplice.Good B) (hj:j≤L) (hT:L<T) :
    run drainSpec X (cfg T 0 0 1 1 (tape T L) B []) j=
      cfg T 0 0 (j+1) 1 (tape T L) B (List.replicate j true) := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change step .search (some (code drainSpec)) X
      (run drainSpec X (cfg T 0 0 1 1 (tape T L) B []) j)=_
    rw [ih (by omega),step_live _ _ _ _ _ _ _ _ _ _ (by decide)
      (PCMClockSplice.read_good _ _ (tape_good _ _)) (PCMClockSplice.read_good _ _ hB)]
    have hw:(tape T L).getD (j+1) 0=1:=by rw [tape_read _ _ _ (by omega)];simp [show j+1≤L by omega]
    have hkeep:(tape T L).set (j+1) 1=tape T L:=(congrArg (fun x=>(tape T L).set (j+1) x) hw.symm).trans (PCMRight.set_same _ _)
    rw [hw]
    simp [drainSpec,moveHead,moveInput,appendAction,hkeep,PCMTablesTail.rep_tail j]

theorem drainRun (X:Word) (T L:Nat) (B:List Nat) (hB:PCMClockSplice.Good B) (hT:L<T) :
    run drainSpec X (cfg T 0 0 1 1 (tape T L) B []) (L+1)=
      cfg T drainSpec.q 0 (L+1) 1 (tape T L) B (mark (List.replicate L true)) := by
  change step .search (some (code drainSpec)) X
    (run drainSpec X (cfg T 0 0 1 1 (tape T L) B []) L)=_
  rw [drainPrefix _ _ _ _ _ hB (by omega) hT,step_live _ _ _ _ _ _ _ _ _ _ (by decide)
    (PCMClockSplice.read_good _ _ (tape_good _ _)) (PCMClockSplice.read_good _ _ hB)]
  have hw:(tape T L).getD (L+1) 0=0:=by rw [tape_read _ _ _ (by omega)];simp
  have hkeep:(tape T L).set (L+1) 0=tape T L:=by rw [←hw,PCMRight.set_same]
  rw [hw]
  simp [drainSpec,moveHead,moveInput,appendAction,hkeep,mark]

def first (d:Nat):Phase:=(PCMCompositionPhases.silentTwin (PCMPolynomialClock.spec d),false)
def drain (d:Nat):Phase:=(drainSpec,decide (d%2≠0))
def stages (d:Nat):List Phase:=[first d,drain d]
theorem clock_emit (d:Nat) (X:Word) (T:Nat) (hT:(X.length+2)^d<T):
    let L:=(X.length+2)^d
    ∃ t z,t≤elapsed (X.length+2) d+L+2 ∧
      iter (step .search (some (code (spec (stages d)))) X)
        (initial .search (some (code (spec (stages d)))) T) t=z ∧
      z.state=(spec (stages d)).q ∧ z.output=mark (List.replicate L true) := by
  intro L
  let A:=tape T L
  let B:=tape T 0
  let M:=decide (d%2≠0)
  let p:=first d
  let q:=drain d
  let full:=stages d
  have hClock:=PCMPolynomialClock.allStages d d X T (by omega) hT
  have hS:=PCMCompositionPhases.twinRun (PCMPolynomialClock.spec d) X T 0 0 0 0 (elapsed (X.length+2) d)
      (zeroTape T) (zeroTape T) [] (zero_good _) (zero_good _)
  change PCMTwinEmbed.run (PCMPolynomialClock.spec d) X (PCMDecisionTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T))
    (elapsed (X.length+2) d)=_ at hClock
  rw [hClock] at hS
  have hR:run p.1 X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (elapsed (X.length+2) d)=
    cfg2 M T p.1.q 0 1 1 A B []:=by
    by_cases he:d%2=0
    · simpa [p,first,PCMPolynomialClock.oriented,he,M,cfg2,PCMCompositionPhases.liftTwin_cfg,A,B,L] using hS
    · simpa [p,first,PCMPolynomialClock.oriented,he,M,cfg2,PCMCompositionPhases.liftTwin_cfg,A,B,L] using hS
  have hFirst:∃ u≤elapsed (X.length+2) d,
      iter (step .search (some (code (spec full))) X)
        (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) u=
        cfg2 M T (offset [p]) 0 1 1 A B []:=by
    cases hm:M
    · have hr:run p.1 X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (elapsed (X.length+2) d)=
          cfg T p.1.q 0 1 1 A B []:=by simpa [cfg2,hm] using hR
      obtain ⟨u,hu,he⟩:=transfer [] p [q] X T 0 0 0 (elapsed (X.length+2) d) 0 1 1
        (zeroTape T) (zeroTape T) A B [] [] (zero_good _) (zero_good _) hr
      exact ⟨u,hu,by simpa [full,stages,p,q,first,cfg2,hm,offset] using he⟩
    · have hr:run p.1 X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (elapsed (X.length+2) d)=
          cfg T p.1.q 0 1 1 B A []:=by simpa [cfg2,hm] using hR
      obtain ⟨u,hu,he⟩:=transfer [] p [q] X T 0 0 0 (elapsed (X.length+2) d) 0 1 1
        (zeroTape T) (zeroTape T) B A [] [] (zero_good _) (zero_good _) hr
      exact ⟨u,hu,by simpa [full,stages,p,q,first,cfg2,hm,offset] using he⟩
  obtain ⟨u,hu,hU⟩:=hFirst
  obtain ⟨v,hv,hV⟩:=transfer [p] q [] X T 0 1 1 (L+1) 0 (L+1) 1 A B A B []
      (mark (List.replicate L true)) (tape_good _ _) (tape_good _ _) (drainRun X T L B (tape_good _ _) hT)
  let G:=step .search (some (code (spec full))) X
  have hv':iter G (cfg2 M T (offset [p]) 0 1 1 A B []) v=
      cfg2 M T (offset full) 0 (L+1) 1 A B (mark (List.replicate L true)):=by
    exact hV
  have hLast:G (cfg2 M T (offset full) 0 (L+1) 1 A B (mark (List.replicate L true)))=
      cfg2 M T (PCMNativePhaseList.width full) 0 (L+1) 1 A B (mark (List.replicate L true)):=by
    have hq:offset full<(spec full).q:=by
      change offset full<PCMNativePhaseList.width full
      have h:=PCMNativePhaseList.width_append full []
      simp only [List.append_nil,PCMNativePhaseList.width] at h
      omega
    have hact:∀ a w v,(spec full).action (offset full) a w v=⟨PCMNativePhaseList.width full,1,w,1,v,1,0⟩:=by
      intro a w v
      change PCMNativePhaseList.action full (offset full) a w v=_
      have he:=PCMNativePhaseList.action_append full [] 0 a w v
      have hw:=PCMNativePhaseList.width_append full []
      simp [PCMNativePhaseList.action,PCMNativePhaseList.shift,PCMNativePhaseList.width] at he hw
      rw [he,hw]
    cases hm:M
    · change step .search (some (code (spec full))) X (cfg T (offset full) 0 (L+1) 1 A B _)=_
      rw [step_live _ _ _ _ _ _ _ _ _ _ hq (PCMClockSplice.read_good _ _ (tape_good _ _)) (PCMClockSplice.read_good _ _ (tape_good _ _)),hact]
      simp [cfg2,hm,moveInput,moveHead,appendAction,A,B]
    · change step .search (some (code (spec full))) X (cfg T (offset full) 0 1 (L+1) B A _)=_
      rw [step_live _ _ _ _ _ _ _ _ _ _ hq (PCMClockSplice.read_good _ _ (tape_good _ _)) (PCMClockSplice.read_good _ _ (tape_good _ _)),hact]
      simp [cfg2,hm,moveInput,moveHead,appendAction,A,B]
  let z:=cfg2 M T (PCMNativePhaseList.width full) 0 (L+1) 1 A B (mark (List.replicate L true))
  refine ⟨u+v+1,z,by omega,?_,?_,?_⟩
  · rw [PCMSearchTwin.initial_cfg]
    change iter G (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) _=_
    rw [iter,iter_add,hU,hv',hLast]
  · exact PCMRunSearchFull.cfg2_search_state _ _ _ _ _ _ _ _ _
  · exact PCMRunSearchFull.cfg2_search_output _ _ _ _ _ _ _ _ _
theorem power_total (d:Nat) : TotalRaw (fun X=>mark (List.replicate ((X.length+2)^d) true)) := by
  let R:=spec (stages d)
  refine ⟨R,2*d+6,by omega,?_⟩
  intro X T hT
  let b:=X.length+2
  let L:=b^d
  let T0:=b^(2*d+4)
  have hb:2≤b:=by dsimp [b];omega
  obtain ⟨ht,hL⟩:=PCMPolynomialClock.horizon_bound b d hb
  have hp:4*T0≤b^(2*d+6):=by
    rw [show 2*d+6=(2*d+4)+2 by omega,Nat.pow_add,Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ ((show 4≤2^2 by decide).trans (Nat.pow_le_pow_left hb 2))
  change b^(2*d+6)≤T at hT
  have hT':L<T:=by change L<T0 at hL;omega
  obtain ⟨t,z,ht',hr,hs,ho⟩:=clock_emit d X T hT'
  have hbound:t≤b^(2*d+6):=by
    change t≤elapsed b d+L+2 at ht'
    change elapsed b d≤T0 at ht
    change L<T0 at hL
    omega
  have hEq:baseRun R X T t=z:=by
    rw [PCMTotalSerial.base_eq,←PCMTotalSerial.iter_eq]
    exact hr
  refine ⟨t,hbound,?_,?_⟩
  · rw [hEq];exact hs
  · rw [hEq];exact ho

theorem power_rep (d:Nat):WRep (fun X=>List.replicate ((X.length+2)^d) true):=
  PCMTotalSerial.to_WRep _ (power_total d)
#print axioms drainPrefix
#print axioms drainRun
#print axioms clock_emit
#print axioms power_total
#print axioms power_rep
end ATG.PaperII.ProducerPower
