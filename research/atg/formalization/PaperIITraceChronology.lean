import PaperIITraceAdvance
/-! Chronological exact row loop: from genuine clock and blank source
initialization, each actual row region is called, then one actual source
step or a frozen terminal clock tick. Final row ends by a real blank
timer read. Row payload supplied as a proved exact physical row-run law. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TraceChronology
open PaperI.Native PCMSearchTwin TraceDispatch TraceDispatchRun TraceAdvance
open PCMSearchPhase (cfg2)
open PCMFiveSector (Packed offset)
open PCMClockSplice (Good tape_good zeroTape)
open PCMRight (tape)
open PCMSimulatedPrefix (srcRun H D)
open PCMCutoff (iter iter_add)

def payload (R:Nat→Word) : Nat→Word
  | 0=>[]
  | j+1=>payload R j++R j

theorem chronological (p:Plan) (X:Word) (T L K:Nat) (R:Nat→Word)
    (hT:L<T) (hInit:offset 0 L 5≤T)
    (rowLaw:∀ j≤L,∀ A:List Nat,∀ out:Word,
      Packed A 0 L (H (srcRun p.P X L j)) (D (srcRun p.P X L j))→
      TraceInputHead.Scratch A (offset 0 L 5) (X.length+1)→
      ∃ u≤K,iter (step .search (some (code (spec p))) X)
        (cfg2 p.M T (start p (srcRun p.P X L j).state) (srcRun p.P X L j).inputHead 0 (j+1) A (tape T L) out) u=
        cfg2 p.M T (start p (srcRun p.P X L j).state+p.W) (srcRun p.P X L j).inputHead
          0 (j+1) A (tape T L) (out++R j))
    (j:Nat) (hj:j≤L):
    ∃ t A,t≤j*(K+40*L+153) ∧
      iter (step .search (some (code (spec p))) X)
        (cfg2 p.M T (start p 0) 0 0 1 (PCMInitPacked.blankPack T L 5) (tape T L) []) t=
      cfg2 p.M T (start p (srcRun p.P X L j).state) (srcRun p.P X L j).inputHead 0 (j+1) A (tape T L) (payload R j) ∧
      Packed A 0 L (H (srcRun p.P X L j)) (D (srcRun p.P X L j)) ∧
      TraceInputHead.Scratch A (offset 0 L 5) (X.length+1) := by
  induction j with
  | zero=>
    let A:=PCMInitPacked.blankPack T L 5
    have hc:srcRun p.P X L 0=PCMDecisionFull.cfg 0 0 0 0 0 0 0 (zeroTape L) (zeroTape L) (zeroTape L) (zeroTape L) (zeroTape L):=by
      unfold srcRun;rw [iter,PCMDecisionFull.initial_cfg];rfl
    have pp:Packed A 0 L (fun _=>0) (fun _ _=>0):=PCMInitPacked.packed_partial T L 5 hInit
    refine ⟨0,A,by omega,?_,?_,TraceInit.initScratch _ _ _ hInit⟩
    · rw [hc];rfl
    · rw [hc]
      apply PCMSimulatedPrefix.packed_congr pp
      · intro i hi
        simp [H,PCMDecisionFull.cfg]
        have he:i=0∨i=1∨i=2∨i=3∨i=4:=by omega
        rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl
      · intro i hi k hk
        have he:i=0∨i=1∨i=2∨i=3∨i=4:=by omega
        rcases he with rfl|rfl|rfl|rfl|rfl <;> simp [D,PCMDecisionFull.cfg,zeroTape]
  | succ j ih=>
    obtain ⟨u,A,hu,hU,pack,scratch⟩:=ih (by omega)
    obtain ⟨v,hv,hV⟩:=rowLaw j (by omega) A (payload R j) pack scratch
    let c:=srcRun p.P X L j
    by_cases hs:c.state<p.P.q
    · obtain ⟨w,B,hw,hW,pp,sc⟩:=live_advance p X T L j A (payload R j++R j) (by omega) hT pack scratch hs
      refine ⟨u+v+w,B,?_,?_,pp,sc⟩
      · rw [Nat.succ_mul];omega
      · rw [iter_add,iter_add,hU,hV,hW];rfl
    · obtain ⟨hW,he⟩:=frozen_advance p X T L j A (payload R j++R j) (by omega) hT pack (by change p.P.q≤c.state;omega)
      refine ⟨u+v+1,A,?_,?_,?_,scratch⟩
      · rw [Nat.succ_mul];omega
      · rw [iter,iter_add,hU,hV,hW];rfl
      · rw [he];exact pack

theorem final (p:Plan) (X:Word) (T L K:Nat) (R:Nat→Word)
    (hT:L<T) (hInit:offset 0 L 5≤T)
    (rowLaw:∀ j≤L,∀ A:List Nat,∀ out:Word,
      Packed A 0 L (H (srcRun p.P X L j)) (D (srcRun p.P X L j))→
      TraceInputHead.Scratch A (offset 0 L 5) (X.length+1)→
      ∃ u≤K,iter (step .search (some (code (spec p))) X)
        (cfg2 p.M T (start p (srcRun p.P X L j).state) (srcRun p.P X L j).inputHead 0 (j+1) A (tape T L) out) u=
        cfg2 p.M T (start p (srcRun p.P X L j).state+p.W) (srcRun p.P X L j).inputHead
          0 (j+1) A (tape T L) (out++R j)):
    ∃ t A,t≤L*(K+40*L+153)+K+1 ∧
      iter (step .search (some (code (spec p))) X)
        (cfg2 p.M T (start p 0) 0 0 1 (PCMInitPacked.blankPack T L 5) (tape T L) []) t=
      cfg2 p.M T (Q p) (srcRun p.P X L L).inputHead 0 (L+1) A (tape T L) (payload R (L+1)) := by
  obtain ⟨u,A,hu,hU,pack,scratch⟩:=chronological p X T L K R hT hInit rowLaw L (by omega)
  obtain ⟨v,hv,hV⟩:=rowLaw L (by omega) A (payload R L) pack scratch
  let c:=srcRun p.P X L L
  obtain ⟨s,x,k,l,m,n,z,U,V,W,C,E,hc,hstate,hinput,_⟩:=PCMSimulatedPrefix.shape p.P X L L
  have hi:c.state<p.P.q+2:=by rw [show c=PCMDecisionFull.cfg s x k l m n z U V W C E from hc];change s<p.P.q+2;omega
  have hh:c.inputHead≤X.length+1:=by rw [show c=PCMDecisionFull.cfg s x k l m n z U V W C E from hc];exact hinput
  have hf:=fork_tick p X T L L c.state c.inputHead A (payload R L++R L) hi (pack 0 (by decide)).good hh (by omega) hT
  rw [if_pos rfl] at hf
  refine ⟨u+v+1,A,by omega,?_⟩
  rw [iter,iter_add,hU,hV,hf];rfl
#print axioms chronological
#print axioms final
end ATG.PaperII.TraceChronology
