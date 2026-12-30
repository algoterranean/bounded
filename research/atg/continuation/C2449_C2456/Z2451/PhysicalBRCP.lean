import PhysicalCost
import NativeRoster2450
namespace ATG.PaperII.BatchPhysical2451
open BatchRuntime2443 (produced concretePack nativeChecker)
open ATG.PaperII.BatchRuntime2449 (legalGenerator feasible guarded_ultrafilter)
open BatchModel (Raw Row Pack BRCP ValidPack)
open PCMEnum (Routine)
open ATG.AdviceNative2431 (Seq represented)
open PaperI.Native (mark unmark unmark_exact)
open Filter
noncomputable section

theorem guarded_stage_success (r:Routine)(m i j:Nat)(F:Raw)
    (hp:ValidPack (nativeChecker r) m (legalGenerator i m) (concretePack j m))
    (hF:mark F∈legalGenerator i m):
    ∃ row,guardStage r m F (i,j)=some row:=by
  cases h:produced j m with
  | none=>
    have he:legalGenerator i m=[]:=by
      have hh:=hp.1
      simp [concretePack,h,BatchRuntime2443.defaultPack] at hh
      exact hh
    rw [he] at hF; contradiction
  | some p=>
    have hp':ValidPack (nativeChecker r) m (legalGenerator i m) p:=by
      simpa [concretePack,h] using hp
    obtain ⟨row,hrow⟩:=BatchModel.acceptedMatch_exists (nativeChecker r) m (mark F)
      (legalGenerator i m,p) hp' hF
    exact ⟨row,by simp [guardStage,h,hrow]⟩

/-- The guarded BRCP premise and D2450's actual native descriptor
coverage yield a stage fixed externally for every represented legal
literal query. This uses the real nonprincipal ultrafilter selected by
R2449, not a new model assumption. -/
theorem actual_guarded_coverage (r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack (feasible r)):
    ∃ U:Ultrafilter Nat,BatchModel.Unbounded (PCMFiniteModel.asLarge U) ∧
      ∀ F:Seq,represented U F →
      (∀ᶠ m in (U:Filter Nat),(RawParser.parse (F m).bits).isSome=true) →
      ∃ i j,∀ᶠ m in (U:Filter Nat),∃ raw row,
        (F m).bits=mark raw ∧ guardStage r m raw (i,j)=some row := by
  obtain ⟨U,hu,hpacks⟩:=guarded_ultrafilter r br
  refine ⟨U,hu,?_⟩
  intro F hF hlegal
  obtain ⟨i,hcover⟩:=ATG.PaperII.NativeRoster2450.represented_legal_query_coverage U F hF hlegal
  obtain ⟨j,hpack⟩:=hpacks i
  have hpack' : ∀ᶠ m in (U:Filter Nat),ValidPack (nativeChecker r) m (legalGenerator i m) (concretePack j m):=hpack
  refine ⟨i,j,(hcover.and (hpack'.and hlegal)).mono (fun m hm=>?_ )⟩
  have hx:(RawParser.parse (F m).bits).isSome=true:=hm.2.2
  obtain ⟨cnf,hcnf⟩:=Option.isSome_iff_exists.mp hx
  have henc:ATG.PaperII.encodeCNF cnf=(F m).bits:=RawParser.parse_sound hcnf
  have hmark:∃ raw,(F m).bits=mark raw:=by
    rw [←henc]
    exact ⟨(cnf.map ATG.PaperII.encodeClause).flatten,rfl⟩
  obtain ⟨raw,he⟩:=hmark
  obtain ⟨row,hrow⟩:=guarded_stage_success r m i j raw hm.2.1 (by simpa [he] using hm.1)
  exact ⟨raw,row,he,hrow⟩

#print axioms guarded_stage_success
#print axioms actual_guarded_coverage
end
end ATG.PaperII.BatchPhysical2451
