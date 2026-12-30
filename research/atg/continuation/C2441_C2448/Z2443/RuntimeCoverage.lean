import RuntimeStages
namespace ATG.PaperII.BatchRuntime2443
open BatchModel (Raw Row Pack Checker ValidPack Unbounded Recipe Rep RosterCoverage)
open ATG.PaperII (Large)
open Filter
open PCMEnum (Routine)
open FiniteFairIndices (squarePrefix square_mem nested_prefix)

/-- Missing physical generator output is not a successful pack except
vacuously on an empty roster, which cannot cover any literal query. -/
def defaultPack:Pack:=⟨[],[]⟩
def concretePack (j m:Nat):Pack:=(produced j m).getD defaultPack

theorem valid_member_produced (r:Routine)(m i j:Nat)(F:Raw)
    (hp:ValidPack (nativeChecker r) m (generator i m) (concretePack j m))
    (hF:F∈generator i m):
    produced j m=some (concretePack j m):=by
  cases h:produced j m with
  | none=>
    have he:generator i m=[]:=by
      have hh:=hp.1
      simp [concretePack,h,defaultPack] at hh
      exact hh
    rw [he] at hF
    contradiction
  | some p=>simp [concretePack,h]

/-- Arithmetic finite selection inside the actual historical ultrafilter. -/
theorem large_some {α:Type} (U:Large Nat)(L:List α)(P:α→Nat→Prop)
    (h:U.mem (fun m=>∃ a∈L,P a m)):
    ∃ a∈L,U.mem (P a):=by
  induction L with
  | nil=>
    exact False.elim (U.proper (U.mono (fun m hm=>by simp at hm) h))
  | cons a L ih=>
    have hi : U.mem (fun m=>P a m ∨ ∃ b∈L,P b m) :=
      U.mono (fun m hm=>by
        obtain ⟨b,hb,hp⟩:=hm
        rcases List.mem_cons.mp hb with he|he
        · exact Or.inl (he ▸ hp)
        · exact Or.inr ⟨b,he,hp⟩) h
    rcases U.split hi with ha|hl
    · exact ⟨a,by simp,ha⟩
    · obtain ⟨b,hb,hp⟩:=ih hl
      exact ⟨b,List.mem_cons_of_mem _ hb,hp⟩

/-- A BRCP-selected fixed pair has actual decoded valid packs on a
U-large set. A represented literal query covered by that pair is
answered before a fixed exterior finite prefix. The chosen stage
itself can be fixed U-largely; no need to assume its coordinate is FP. -/
theorem fixed_runtime_stage (r:Routine)(U:Large Nat)(uu:Unbounded U)
    (F:Nat→Raw)(i j:Nat)
    (hp:U.mem (fun m=>ValidPack (nativeChecker r) m (generator i m) (concretePack j m)))
    (hF:U.mem (fun m=>F m∈generator i m)):
    ∃ k l, U.mem (fun m=>∃ row,
      fairRuntime r m (F m)=some ((k,l),row) ∧
      stage r m (F m) (k,l)=some row) := by
  let pref:=squarePrefix (max i j+1)
  have hgood:=U.inter (uu (max i j+1)) (U.inter hp hF)
  have hfixed : U.mem (fun m=>∃ ij∈pref,∃ row,
      fairRuntime r m (F m)=some (ij,row) ∧ stage r m (F m) ij=some row) := by
    apply U.mono _ hgood
    intro m hm
    have hprod:=valid_member_produced r m i j (F m) hm.2.1 hm.2.2
    obtain ⟨row,hrow⟩:=stage_success r m (F m) (i,j) (concretePack j m) hprod hm.2.1 hm.2.2
    obtain ⟨⟨ij,row'⟩,hs,hfair⟩:=fair_success r m i j (F m) row (by omega) (by omega) hrow
    obtain ⟨hin,hstage⟩:=runtime_sound _ _ _ _ _ _ hs
    exact ⟨ij,hin,row',hfair,hstage⟩
  obtain ⟨⟨k,l⟩,_,hv⟩:=large_some U pref _ hfixed
  exact ⟨k,l,hv⟩

/-- The actual BRCP data and genuine nonprincipal ultrafilter construction
deliver a selected fixed runtime stage for every represented query,
assuming its explicit all-fiber roster generator occurs in the actual
descriptor enumeration. This is algorithm-level coverage, not a
physical native compiler or model existence claim. -/
theorem actual_br_coverage (r:Routine)(PSet:(Nat→Prop)→Prop)
    (br:BatchModel.BRCP (nativeChecker r) generator concretePack PSet)
    (closed:BatchModel.SuccessClosure (nativeChecker r) generator concretePack PSet)
    (initial:BatchModel.Region PSet)
    (recipes:Nat→Recipe Raw)(coverage:BatchModel.RosterCoverage generator recipes):
    ∃ U:Ultrafilter Nat, let V:=ATG.PaperII.PCMFiniteModel.asLarge U
      Unbounded V ∧ ∀ F:Nat→Raw, Rep V recipes F →
      ∃ k l,V.mem (fun m=>∃ row,
        fairRuntime r m (F m)=some ((k,l),row) ∧ stage r m (F m) (k,l)=some row) := by
  obtain ⟨U,hu,hpacks⟩:=BatchModel.batch_ultrafilter _ _ _ _ br closed initial
  refine ⟨U,hu,?_⟩
  intro F hF
  obtain ⟨i,hi⟩:=BatchModel.whole_fiber_coverage _ _ coverage _ F hF
  exact fixed_runtime_stage r _ hu F i _ (hpacks i) hi

#print axioms valid_member_produced
#print axioms large_some
#print axioms fixed_runtime_stage
#print axioms actual_br_coverage
end ATG.PaperII.BatchRuntime2443
