import BufferedNative2471

/-! Actual fixed WRep native routine -> actual terminal initialized
ordinary grid with buffered physical output. The prepared simulator's
tape (not merely its accepting state) is retained through the exact
physical capacity and initializer machines. -/
namespace ATG.PaperII.SearchShadow2463
open PaperI.Native Loader
open PNP.TM PNP.TM.Tape PNP.Strings PNP.Complexity
open PaperI.ConventionalTrack PaperI.ConventionalInit
open PCMEnum PCMKernelClosure
open CanonicalRecords (records)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem initialized_run_grid2471 {n:Nat} (M:TM n) (p:Polynomial) (d:Nat)
    (hM:∀ F:BitString,∃ tape,RunBounded M (initTape F) tape (p.eval F.length) ∧
      TapeEquiv tape (budgetTapeFor (budgetCount d F.length) F))
    (E F:Bits) (C:Code) (hp:parseMarked .decision E=some C)
    (t:Nat) (cs:List PaperI.Native.Config) (h:firstTerminalRows .decision C F t cs)
    (ht:t≤(F.length+2)^d) :
    let z:=cs.getD t (initial .decision (some C) t)
    ∃ k,k≤p.eval F.length+simulatorExtraTime d F.length ∧ ∃ final:Tape,
      steps (initializedMachine M C) (initConfig (initializedMachine M C) F) k=
        ⟨.halted (if z.state=C.q then .accept else .reject),final⟩ ∧
      TapeEquiv final (preparedTape F z (gridWidth d F.length) [] []) := by
  dsimp only
  let H:=gridWidth d F.length
  let b:=budgetCount d F.length
  let z:=cs.getD t (initial .decision (some C) t)
  let result:=if z.state=C.q then HaltState.accept else HaltState.reject
  obtain ⟨tf,⟨a,ha,haRun,_⟩,hte⟩:=hM F
  obtain ⟨j,hj,tinit,hiRun,hie⟩:=initializer_run F C t ((F.length+2)^d)
  have hte':TapeEquiv tf (budgetTapeFor ((F.length+2)^d+1) F):=hte
  obtain ⟨middle,hmid,hmidEq⟩:=run_of_tapeEquiv initializer hte' hiRun
  obtain ⟨u,hu,huRun⟩:=seq_bounded_runs M initializer _ _ _ a j .accept haRun hmid
  have hcap:=allocated_width_covers d F.length t ht
  have hprep:=prepared_first_terminal E F C hp t H cs h hcap.1 hcap.2 [] []
  have hmiddle:TapeEquiv middle (preparedTape F (initial .decision (some C) t) H [] []):=hmidEq.trans hie
  obtain ⟨final,hfin,hfe⟩:=run_of_tapeEquiv (fullMachine C) hmiddle hprep
  obtain ⟨k,hk,hr⟩:=seq_bounded_runs (PNP.TM.seq M initializer) (fullMachine C)
    _ _ _ u (t*(48*(H+1)+12)+1) result huRun hfin
  refine ⟨k,?_,final,hr,hfe⟩
  have hmul:=Nat.mul_le_mul_right (48*(H+1)+12) ht
  change j ≤ initializerTime F.length b at hj
  change k≤u+(t*(48*(H+1)+12)+1) at hk
  change k≤p.eval F.length+(initializerTime F.length b+(F.length+2)^d*(48*(H+1)+12)+1)
  omega

/-- Uniform actual ordinary machine for each fixed WRep function,
polynomially bounded output-grid run. Its prepared terminal tape
contains exactly the marked answer in the third work track, proved
by the shadow execution and first-terminal capacity lemmas. -/
theorem wrep_prepared_grid2471 (f:Word→Word)(hf:WRep f):
    ∃ (n:Nat) (M:TM n) (p:Polynomial) (d:Nat),∀ F:Word,
    ∃ (t:Nat) (c:PaperI.Native.Config) (k:Nat) (tape:Tape),
      t≤(F.length+2)^d ∧ c.output=mark (f F) ∧ c.output.length≤(F.length+2)^d ∧
      k≤p.eval F.length ∧
      steps M (initConfig M F) k=⟨.halted .accept,tape⟩ ∧
      TapeEquiv tape (preparedTape F (shadowConfig t c) (gridWidth d F.length) [] []) :=by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨C,hC,hLegal⟩:=wrep_parse2471 r hr
  let D:=shadowCode C
  let d:=r.degree
  have hD:Legal .decision D:=shadowCode_legal C hLegal
  have hp:parseMarked .decision (markedCode .decision D)=some D:=serialize_exact _ _ hD
  obtain ⟨n,M,q,hM⟩:=actual_capacity_machine d
  obtain ⟨p,hpdom⟩:=simulatorExtraTime_poly d
  let K:=initializedMachine M D
  refine ⟨_,K,Polynomial.add q p,d,?_⟩
  intro F
  obtain ⟨t,c,ht,htrace,hz,hstate,houtput⟩:=wrep_shadow_first2471 r hr C hC hLegal F
  obtain ⟨k,hk,tape,hrun,heq⟩:=initialized_run_grid2471 M q d hM _
    F D hp t (records D F t) htrace ht
  rw [hz] at hrun heq
  have hs:(shadowConfig t c).state=D.q:=hstate
  rw [if_pos hs] at hrun
  have hlen:c.output.length≤(F.length+2)^d:=by
    obtain ⟨_,ho⟩:=wrep_search_final2471 r hr C hC F
    have hb:=search_output_bound C F ((F.length+2)^d) ((F.length+2)^d)
    rw [ho,←houtput] at hb
    exact hb
  refine ⟨t,c,k,tape,ht,houtput,hlen,?_,hrun,heq⟩
  rw [PNP.Complexity.Polynomial.eval_add]
  exact hk.trans (Nat.add_le_add_left (hpdom F.length) _)

#print axioms initialized_run_grid2471
#print axioms wrep_prepared_grid2471
end
end ATG.PaperII.SearchShadow2463
