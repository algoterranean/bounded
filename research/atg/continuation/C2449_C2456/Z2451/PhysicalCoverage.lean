import PhysicalNative
import PhysicalBRCP
namespace ATG.PaperII.BatchPhysical2451
open BatchModel (BRCP Raw)
open BatchRuntime2443 (nativeChecker)
open ATG.PaperII.BatchRuntime2449 (legalGenerator feasible)
open PCMEnum (Routine)
open ATG.AdviceNative2431 (Seq represented)
open PaperI.Native Loader
open ATG.PaperII.BatchPrefixRuntime (commonDegree rankName traceName clockName staticName_exact firstRecord_name clockName_exact)
open Filter ATG.TwoSorted
open PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.TransitionProof
open ATG.BinaryPVCut (decodeBits)
noncomputable section

/-- Combining the corrected actual BRCP premise, actual descriptor
coverage, explicit physical-stage body loop, ordinary-to-native
compiler, common internal degree and physical history yields U-large
first terminal native record existence for every represented legal
literal query. No separate positive solver is postulated. -/
theorem physical_guarded_coverage {n:Nat}(body:PNP.TM.TM n)(r:Routine)(C a:Nat)
    (hb:BodyContract body r (stageBudget r C a))
    (br:BRCP (nativeChecker r) legalGenerator BatchRuntime2443.concretePack (feasible r)):
    ∃ U:Ultrafilter Nat,BatchModel.Unbounded (PCMFiniteModel.asLarge U) ∧
      ∀ F:Seq,represented U F →
      (∀ᶠ m in (U:Filter Nat),(RawParser.parse (F m).bits).isSome=true) →
      ∃ v:Bool,∀ᶠ m in (U:Filter Nat),∃ raw T Z W,
        (F m).bits=mark raw ∧
        Term (solverCode body m) raw (commonDegree (List.replicate m true)) T Z W ∧
        (Z.getD T (initial .decision (some (solverCode body m)) T)).state=
          if v then (solverCode body m).q else (solverCode body m).q+1 := by
  obtain ⟨U,hu,hcoverage⟩:=actual_guarded_coverage r br
  refine ⟨U,hu,?_⟩
  intro F hF hlegal
  obtain ⟨i,j,hstage⟩:=hcoverage F hF hlegal
  obtain ⟨M,hM⟩:=fixed_prefix_native body r C a hb i j
  have htail:∀ᶠ m in (U:Filter Nat),M≤m:=hu M
  let P:=fun (v:Bool) (m:Nat)=>∃ raw T Z W,
    (F m).bits=mark raw ∧
    Term (solverCode body m) raw (commonDegree (List.replicate m true)) T Z W ∧
    (Z.getD T (initial .decision (some (solverCode body m)) T)).state=
      if v then (solverCode body m).q else (solverCode body m).q+1
  have hsome:∀ᶠ m in (U:Filter Nat),P true m ∨ P false m:=by
    apply (htail.and (hstage.and hlegal)).mono
    intro m hm
    obtain ⟨raw,row,he,hs⟩:=hm.2.1
    have hlegal':(RawParser.parse (mark raw)).isSome=true:=by simpa [he] using hm.2.2
    obtain ⟨v,T,Z,W,hv,ht,hstate⟩:=hM m raw row hm.1 hlegal' hs
    cases h:v.2.bit
    · exact Or.inr ⟨raw,T,Z,W,he,ht,by simpa [h] using hstate⟩
    · exact Or.inl ⟨raw,T,Z,W,he,ht,by simpa [h] using hstate⟩
  have hs':(PCMFiniteModel.asLarge U).mem (fun m=>P true m∨P false m):=hsome
  rcases (PCMFiniteModel.asLarge U).split hs' with h|h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

/-- Actual coordinate literal packet name format required by NativeSolverData.
This is pointwise; represented closure of the packed-record sequences is
still a separate obligation. -/
theorem coordinate_packet_of_term {n:Nat}(body:PNP.TM.TM n)(m:Nat)(F:Seq)
    (raw:Bits)(T:Nat)(Z:List Config)(W:Nat→Nat)(v:Bool)
    (hF:(F m).bits=mark raw)
    (ht:Term (solverCode body m) raw (commonDegree (List.replicate m true)) T Z W)
    (hv:(Z.getD T (initial .decision (some (solverCode body m)) T)).state=
      if v then (solverCode body m).q else (solverCode body m).q+1):
    let D:=solverCode body m
    let E:=decodeBits (markedCode .decision D)
    let R:=decodeBits (rankName D)
    let record:=decodeBits (traceName D raw T Z)
    let clock:=decodeBits (clockName (raw.length+2) T (commonDegree (List.replicate m true)))
    Eval listModel (bodyEnv D.q (width D.q))
      (fun i=>if i=0 then E.bits else R.bits) (staticFormula .decision) ∧
    Eval listModel (dynamicEnv D.q (width D.q) raw.length T)
      (traceStrings E.bits record.bits (F m).bits) (firstRecord v) ∧
    checkPackedClock (raw.length+2) T (commonDegree (List.replicate m true)) clock.bits=true:=by
  dsimp only
  rw [ATG.PaperII.BatchPrefixRuntime.codeName_bits,ATG.PaperII.BatchPrefixRuntime.rankName_bits,
    ATG.PaperII.BatchPrefixRuntime.traceName_bits,ATG.PaperII.BatchPrefixRuntime.clockName_bits,hF]
  have htime:=((term_clock_exact _ _ _ _ _).mp ⟨W,ht⟩).2.2
  exact ⟨staticName_exact _ (solverCode_legal _ _),
    firstRecord_name _ _ _ _ v (solverCode_legal _ _) ht.2.1 hv,
    clockName_exact _ _ _ (by omega) ht.2.1.2.1 htime⟩

#print axioms physical_guarded_coverage
#print axioms coordinate_packet_of_term
end
end ATG.PaperII.BatchPhysical2451
