import PaperIConventionalInitializer
import PaperIConventionalCapacity
import PaperIConventionalClass

/-! Actual initialized single-tape simulation of any fixed legal original
five-work-tape native polynomial decision routine. The existing physical
polynomial budget machine is sequenced with the checked initializer and
the actual single-tape simulator. No assumption of class closure or
prepared-input oracle remains in this simulation theorem. -/
namespace PaperI.ConventionalInit
open PNP.TM PNP.TM.Tape PNP.Strings PNP.Problems PNP.Complexity
open PaperI.ConventionalTrack PaperI.Native
open PaperI.ConventionalDecode PaperI.RawSearchDecisionCompiler
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def budgetCount (d n:Nat) : Nat := (n+2)^d+1
def gridWidth (d n:Nat) : Nat := n+budgetCount d n
def simulatorExtraTime (d n:Nat) : Nat :=
  initializerTime n (budgetCount d n)+(n+2)^d*(48*(gridWidth d n+1)+12)+1

theorem polyDom_power (d:Nat) : Polynomial.PolyDom (fun n=>(n+2)^d) := by
  refine ⟨PNP.Intuitionistic.SATArithmetic.MachineComplexity.clockPolynomial d,?_⟩
  intro n
  rw [PNP.Intuitionistic.SATArithmetic.MachineComplexity.clockPolynomial_eval]

theorem simulatorExtraTime_poly (d:Nat) : Polynomial.PolyDom (simulatorExtraTime d) := by
  unfold simulatorExtraTime initializerTime budgetCount gridWidth replaceTime
  repeat' first
    | exact polyDom_power d
    | exact Polynomial.polyDom_id
    | apply Polynomial.polyDom_const
    | apply Polynomial.polyDom_add
    | apply Polynomial.polyDom_mul

def initializedMachine {n:Nat} (M:TM n) (C:Code) := PNP.TM.seq (PNP.TM.seq M initializer) (fullMachine C)

theorem initialized_run {n:Nat} (M:TM n) (p:Polynomial) (d:Nat)
    (hM:∀ F:BitString,∃ tape,RunBounded M (initTape F) tape (p.eval F.length) ∧
      TapeEquiv tape (budgetTapeFor (budgetCount d F.length) F))
    (E F:Bits) (C:Code) (hp:parseMarked .decision E=some C)
    (t:Nat) (cs:List PaperI.Native.Config) (h:firstTerminalRows .decision C F t cs)
    (ht:t≤(F.length+2)^d) :
    let z:=cs.getD t (initial .decision (some C) t)
    ∃ k,k≤p.eval F.length+simulatorExtraTime d F.length ∧
      (steps (initializedMachine M C) (initConfig (initializedMachine M C) F) k).state=
        .halted (if z.state=C.q then .accept else .reject) := by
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
  refine ⟨k,?_,?_⟩
  · have hmul:=Nat.mul_le_mul_right (48*(H+1)+12) ht
    change j ≤ initializerTime F.length b at hj
    change k≤u+(t*(48*(H+1)+12)+1) at hk
    change k≤p.eval F.length+(initializerTime F.length b+(F.length+2)^d*(48*(H+1)+12)+1)
    omega
  · exact congrArg PNP.TM.Config.state hr

theorem total_native_runner_inP (L:Language) (E:Bits) (C:Code) (d:Nat)
    (hd:0<d) (hp:parseMarked .decision E=some C)
    (hc:∀ F:Bits,∃ (t:Nat) (cs:List PaperI.Native.Config) (v:Bool),t≤(F.length+2)^d ∧ firstTerminalRows .decision C F t cs ∧
      (cs.getD t (initial .decision (some C) t)).state=(if v then C.q else C.q+1) ∧
      (v=true ↔ L F)) : inP L := by
  obtain ⟨n,M,q,hM⟩:=actual_capacity_machine d
  obtain ⟨p,hpdom⟩:=simulatorExtraTime_poly d
  let D:=initializedMachine M C
  let P:=Polynomial.add q p
  have hrun (F:BitString) :
      ∃ (k:Nat) (v:Bool),k≤P.eval F.length ∧
        (steps D (initConfig D F) k).state=.halted (if v then .accept else .reject) ∧
        (v=true↔L F) := by
    obtain ⟨t,cs,v,ht,hh,hstate,hv⟩:=hc F
    obtain ⟨k,hk,he⟩:=initialized_run M q d hM E F C hp t cs hh ht
    rw [hstate] at he
    refine ⟨k,v,?_,?_,hv⟩
    · change k ≤ (Polynomial.add q p).eval F.length
      rw [PNP.Complexity.Polynomial.eval_add]
      exact hk.trans (Nat.add_le_add_left (hpdom F.length) _)
    · cases v <;> simpa [D] using he
  refine ⟨_,D,?_,P,?_⟩
  · intro F
    obtain ⟨k,v,hk,hstate,hv⟩:=hrun F
    refine ⟨⟨k,_,hstate⟩,?_⟩
    cases v with
    | false=>
      have hn:¬L F:=by intro hh;have ht:=hv.mpr hh;contradiction
      constructor
      · rintro ⟨j,hj⟩
        exact (not_accept_and_reject D F j k hj hstate).elim
      · intro hL; exact (hn hL).elim
    | true=>exact ⟨fun _=>hv.mp rfl,fun _=>⟨k,hstate⟩⟩
  · intro F
    obtain ⟨k,v,hk,hstate,_⟩:=hrun F
    exact ⟨_,PNP.Intuitionistic.SATArithmetic.MachineComplexity.halt_at_bound hk hstate⟩

theorem single_tape_simulation_exact : singleTapeSimulation := by
  intro L E C d hd hp hc
  exact total_native_runner_inP L E C d hd hp hc

theorem native_polySAT_in_PNP_P (h:NativePolySAT) : inP nativeSATLanguage :=
  native_lang_inP_of_simulation single_tape_simulation_exact h

#print axioms polyDom_power
#print axioms simulatorExtraTime_poly
#print axioms initialized_run
#print axioms total_native_runner_inP
#print axioms single_tape_simulation_exact
#print axioms native_polySAT_in_PNP_P
end
end PaperI.ConventionalInit
