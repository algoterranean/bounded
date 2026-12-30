import PhysicalTapeRepair
namespace ATG.PaperII.BatchPhysical2459
open ATG.PaperII.BatchPhysical2451 PNP.TM
open ATG.PaperII.BatchRuntime2443
open ATG.PaperII.BatchModel (Raw Row)
open ATG.PaperII.PCMEnum (Routine)
noncomputable section

theorem impossible_old_body {n:Nat}(body:TM n)(r:Routine)(budget:Nat→Raw→Pair→Nat):
    ¬BodyContract body r budget:=by
  intro h
  have hlegal:(RawParser.parse (PaperI.Native.mark [])).isSome=true :=by decide
  obtain ⟨t,_,hr⟩:=h.2 1 [] hlegal
  have hc:1<cells (stateTape 1 [] []) :=by decide
  exact no_exact_answer_from_nontrivial body _ t false hc (congrArg Config.tape hr)

theorem impossible_old_malformed {n:Nat}(body:TM n)(C d:Nat):
    ¬MalformedContract body C d:=by
  intro h
  have hbad:(RawParser.parse (PaperI.Native.mark [false])).isSome=false :=by decide
  obtain ⟨t,_,hr⟩:=h 1 [false] hbad
  have hc:1<cells (stateTape 1 [false] (schedule 1)) :=by decide
  exact no_exact_answer_from_nontrivial body _ t false hc (congrArg Config.tape hr)

theorem linked_equiv {n:Nat}(body:TM n)(r:Routine)(budget:Nat→Raw→Pair→Nat)
    (hb:BodyEquiv body r budget)(m:Nat)(F:Raw)(v:Pair×Row)
    (hlegal:(RawParser.parse (PaperI.Native.mark F)).isSome=true)
    (h:guardedRuntime r m F (schedule m)=some v):
    ∃ t,t≤runBudget r budget m F (schedule m)+1 ∧
      (steps (linked body) (initConfig (linked body)
        (ATG.PaperII.BatchPrefixRuntime.full (List.replicate m true) F)) t).state =
        .halted (verdict v.2.bit):=by
  obtain ⟨t,ht,hr⟩:=loop_equiv body r budget hb m F _ v (suffix_initial _) hlegal h
  let actual := steps (RepeatUntilReject.machine body)
        ⟨.running (RepeatUntilReject.machine body).start,stateTape m F (schedule m)⟩ t
  have heq:actual=⟨.halted .accept,actual.tape⟩:=config_state_eq actual _ hr.1
  let final := steps verdictMachine ⟨.running verdictMachine.start,actual.tape⟩ 1
  have hfinal:final.state=.halted (verdict v.2.bit):=by
    have hx:=steps_TapeEquiv verdictMachine (.running verdictMachine.start) hr.2 1
    rw [verdict_run] at hx
    exact hx.1
  obtain ⟨u,hu,hout⟩:=seq_bounded_runs (RepeatUntilReject.machine body) verdictMachine
    _ _ _ t 1 (verdict v.2.bit) heq (config_state_eq final _ hfinal)
  rw [state_initial] at hout
  exact ⟨u,by omega,congrArg Config.state hout⟩

theorem linked_equiv_malformed {n:Nat}(body:TM n)(C d:Nat)
    (hb:MalformedEquiv body C d)(m:Nat)(F:Raw)
    (hbad:(RawParser.parse (PaperI.Native.mark F)).isSome=false):
    ∃ t,t≤C*(m+F.length+2)^d+C+1 ∧
      (steps (linked body) (initConfig (linked body)
        (ATG.PaperII.BatchPrefixRuntime.full (List.replicate m true) F)) t).state =
        .halted .reject:=by
  obtain ⟨t,ht,hr⟩:=hb m F hbad
  let actual:=steps body ⟨.running body.start,stateTape m F (schedule m)⟩ t
  obtain ⟨u,hu,hloop⟩:=RepeatUntilReject.stop body _ _ t (config_state_eq actual _ hr.1)
  let final:=steps verdictMachine ⟨.running verdictMachine.start,actual.tape⟩ 1
  have hf:final.state=.halted (verdict false):=by
    have hx:=steps_TapeEquiv verdictMachine (.running verdictMachine.start) hr.2 1
    rw [verdict_run] at hx
    exact hx.1
  obtain ⟨k,hk,hout⟩:=seq_bounded_runs (RepeatUntilReject.machine body) verdictMachine
    _ _ _ u 1 (verdict false) hloop (config_state_eq final _ hf)
  rw [state_initial] at hout
  exact ⟨k,by omega,congrArg Config.state hout⟩

#print axioms impossible_old_body
#print axioms impossible_old_malformed
#print axioms linked_equiv
#print axioms linked_equiv_malformed
end
end ATG.PaperII.BatchPhysical2459
