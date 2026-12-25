import PaperIISourceVirtualPackedRelation
/-! Genuine compressed physical one-work execution of the source
reading its supplied virtual input, with exact output-sector updates.
This uses the existing finite native simulator, not an abstract
five-work implementation as a substitute for the physical table. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceVirtualPhysical
open PaperI.Native ATG.PaperII.FairProducer
open ATG.PaperII.SourceVirtualInput ATG.PaperII.SourceVirtualWhole
open ATG.PaperII.SourceVirtualPackedRelation
open ATG.PaperII.PCMSimulatedPrefix (H D packed_congr)
open ATG.PaperII.PCMFiveSector (Packed scanValue)
open ATG.PaperII.PCMFiveWrites (heads vals editAll)
open ATG.PaperII.PCMSourceSimulator (rowId writes sourceRow dest readBase)
open ATG.PaperII.PCMSearchBuffer (srun buffer buffer_length buffer_good)
open ATG.PaperII.PCMClockSplice (Good read_good)
abbrev Bits := PaperI.Native.Bits

theorem run_shape (P:Search) (F G:Bits) (L ext t:Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (ht:t≤L) :
    ∃ s k l m n p A B C E X,
      run P F G L ext t=ATG.PaperII.PCMDecisionFull.cfg s ext k l m n p A B C E X ∧
      k≤L ∧ l≤L ∧ m≤L ∧ n≤L ∧ p≤L ∧
      A.length=L+1 ∧ B.length=L+1 ∧ C.length=L+1 ∧ E.length=L+1 ∧ X.length=L+1 ∧
      Good A ∧ Good B ∧ Good C ∧ Good E ∧ Good X := by
  obtain ⟨s,h,k,l,A,B,out,hcfg,_,hlen,hA,hB⟩:=ATG.PaperII.PCMSearchBuffer.exact_buffer P F L t ht
  have hv:=source_inv P F L t
  rw [hcfg] at hv
  have hk:k≤t:=hv.2.2.2.1 _ (by simp [ATG.PaperII.PCMSearchTwin.cfg])
  have hl:l≤t:=hv.2.2.2.1 _ (by simp [ATG.PaperII.PCMSearchTwin.cfg])
  have hAl:A.length=L+1:=(hv.2.2.2.2.2.1 _ (by simp [ATG.PaperII.PCMSearchTwin.cfg])).1
  have hBl:B.length=L+1:=(hv.2.2.2.2.2.1 _ (by simp [ATG.PaperII.PCMSearchTwin.cfg])).1
  have hh:h≤F.length+1:=hv.2.1
  refine ⟨s,k,l,h,h,out.length,A,B,inputTape L F,originTape L,buffer L out,?_,
    hk.trans ht,hl.trans ht,hh.trans hL,hh.trans hL,hlen.trans ht,hAl,hBl,
    input_length L F (by omega),origin_length _,buffer_length _ _ (by omega),
    hA,hB,input_good _ _,origin_good _,buffer_good _ _⟩
  rw [exact_run P F G L ext t hL he ht,hcfg,lift_cfg]

theorem run_heads (P:Search) (F G:Bits) (L ext t:Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (ht:t≤L) (i:Nat) (hi:i<5) :
    H (run P F G L ext t) i≤L := by
  obtain ⟨s,k,l,m,n,p,A,B,C,E,X,h, hk,hl,hm,hn,hp,_⟩:=run_shape P F G L ext t hL he ht
  rw [h]
  have hc:i=0∨i=1∨i=2∨i=3∨i=4:=by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem run_input (P:Search) (F G:Bits) (L ext t:Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (ht:t≤L) :
    (run P F G L ext t).inputHead=ext:=(exact_output _ _ _ _ _ _ hL he ht).2.1

theorem actual_physical_step (P:Search) (F G:Bits) (L ext T b t:Nat) (A:List Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (ht:t<L)
    (hLive:(run P F G L ext t).state<P.q)
    (pack:Packed A b L (H (run P F G L ext t)) (D (run P F G L ext t))) :
    let c:=run P F G L ext t
    let c':=run P F G L ext (t+1)
    ∃ u B,u≤40*L+152 ∧
      ATG.PaperII.PCMCutoff.iter (step .decision (some (ATG.PaperII.PCMDecisionCounter.code
        (ATG.PaperII.PCMSourceSimulator.spec (spec P)))) G)
        (ATG.PaperII.PCMDecisionCounter.cfg T (readBase c.state) ext b A) u=
        ATG.PaperII.PCMDecisionCounter.cfg T (dest (spec P) c'.state) ext b B ∧
      Packed B b L (H c') (D c') := by
  intro c c'
  let R:=spec P
  let r:=rowId c.state (inputSymbol G ext) (scanValue (H c) (D c) 5)
  let W:=writes R r
  have hstep: c'=step .decision (some (ATG.PaperII.PCMDecisionFull.code R)) G c:=rfl
  obtain ⟨s,k,l,m,n,p,X,Y,Z,E,V,hcfg,hk,hl,hm,hn,hp,hXl,hYl,hZl,hEl,hVl,hX,hY,hZ,hE,hV⟩:=
    run_shape P F G L ext t hL he (by omega)
  have hcfg':c=ATG.PaperII.PCMDecisionFull.cfg s ext k l m n p X Y Z E V:=hcfg
  have hs:s<R.q:=by
    change c.state<P.q at hLive
    rw [hcfg'] at hLive
    exact hLive
  have hre:=arbitrary_relation R G L s ext k l m n p X Y Z E V hs hk hl hm hn hp hXl hYl hZl hEl hVl hX hY hZ hE hV
  have hr' : c'.state=(sourceRow R r).dest ∧ c'.inputHead=moveInput G.length ext (sourceRow R r).inputMove ∧
      (∀ i<5,H c' i=heads W (H c) 5 i) ∧
      (∀ i<5,∀ j≤L,D c' i j=vals W (H c) (D c) 5 i j) := by
    dsimp [r,W]
    rw [hstep,hcfg']
    exact hre
  obtain ⟨hstate,hinput,hhead,hdata⟩:=hr'
  have hmoves:∀ i<5,moveHead (H c i) (W.dir i)≤L:=by
    intro i hi
    have hh:=hhead i hi
    rw [heads,if_pos hi] at hh
    rw [←hh]
    exact run_heads P F G L ext (t+1) hL he (by omega) i hi
  obtain ⟨u,hu,hphys,hpack⟩:=ATG.PaperII.PCMSourceSimulator.simulated_step
    R G T c.state ext b L A (H c) (D c) pack hLive he hmoves
  have hinput':c'.inputHead=ext:=run_input _ _ _ _ _ _ hL he (by omega)
  rw [hinput'] at hinput
  refine ⟨u,editAll W b L (H c) A 5,hu,?_,?_⟩
  · rw [hstate]
    change _=ATG.PaperII.PCMDecisionCounter.cfg T (dest R (sourceRow R r).dest)
      (moveInput G.length ext (sourceRow R r).inputMove) b (editAll W b L (H c) A 5) at hphys
    rw [←hinput] at hphys
    exact hphys
  · exact packed_congr hpack (fun i hi=>(hhead i hi).symm) (fun i hi j hj=>(hdata i hi j hj).symm)

#print axioms run_shape
#print axioms run_heads
#print axioms run_input
#print axioms actual_physical_step
end ATG.PaperII.SourceVirtualPhysical
