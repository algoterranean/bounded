import PositiveMask
namespace ATG.PaperII.CensusESCov2710
open BatchModel CensusSpecialize2702 ConePack
open PCMClocked PCMEnum PCMNativeCert RawGuard2694
open PaperI.Native (mark)

def sourceMask (C:List Raw)(N:Nat)(H:Routine)(hc:Raw):Option Mask := do
  let c←decodeCert hc
  let wire←searchCert H (mark (List.replicate N true)) c
  activeMask C wire

theorem sourceMask_exact (C:List Raw)(N:Nat)(H:Routine)(hc:Raw)(rs:Mask)
    (hh:sourceMask C N H hc=some rs):
    activeMask C (searchValue H (mark (List.replicate N true)))=some rs := by
  unfold sourceMask at hh
  cases hd:decodeCert hc with
  | none=>simp [hd,Bind.bind,Option.bind] at hh
  | some c=>
    cases he:searchCert H (mark (List.replicate N true)) c with
    | none=>simp [hd,he,Bind.bind,Option.bind] at hh
    | some wire=>
      rw [searchCert_sound he]
      simpa [hd,he,Bind.bind,Option.bind] using hh

/-- Catalogue index determines the actual supplier; the packet supplies
only the original raw producer history and complete guard histories. -/
def guardedCatalogue (C:List Raw)(N i:Nat)(H:Nat→Routine)(F:Raw)
    (atRecipe:Nat→Routine)(inputs:Nat→List Raw)(wire:Raw):Bool :=
  match decode wire with
  | some [hc,gs] =>
    match sourceMask C N (H i) hc with
    | none=>false
    | some rs=> (!(negatives rs).isEmpty && residual (negatives rs)==F) &&
                 failedPrefix atRecipe i F inputs gs
  | _=>false

theorem guardedCatalogue_exact (C:List Raw)(N i:Nat)(H:Nat→Routine)(F:Raw)
    (atRecipe:Nat→Routine)(inputs:Nat→List Raw)(hc gs:Raw)
    (hh:guardedCatalogue C N i H F atRecipe inputs (encode [hc,gs])=true):
    (∃ rs,activeMask C (searchValue (H i) (mark (List.replicate N true)))=some rs ∧
       F=residual (negatives rs) ∧ negatives rs≠[]) ∧
    ∀ j≤i,∀ x∈inputs j,val F (searchValue (atRecipe j) x)=false := by
  simp only [guardedCatalogue,decode_complete] at hh
  cases hs:sourceMask C N (H i) hc with
  | none=>simp [hs] at hh
  | some rs=>
    simp only [hs,Bool.and_eq_true,beq_iff_eq] at hh
    have hn:negatives rs≠[]:=by
      cases he:negatives rs
      · simp [he] at hh
      · simp
    exact ⟨⟨rs,sourceMask_exact _ _ _ _ _ hs,hh.1.2.symm,hn⟩,
      fun j hj=>failedPrefix_sound _ _ _ _ _ hh.2 j hj⟩

/-- Exact fixed-source decoder. Its only inputs are the seed and purported
residual witness; C and H are fixed computable routines. -/
def sourceLift (C:Nat→List Raw)(H:Nat→Raw)(N:Nat)(w:Raw):Option (Nat×Raw) := do
  let rs←activeMask (C N) (H N)
  fromResidual rs w

theorem sourceLift_missed (C:Nat→List Raw)(H:Nat→Raw)(N:Nat)(w F:Raw)
    (h:activeResidual (C N) (H N) F=true)(hv:val F w=true):
    ∃ rs i a, activeMask (C N) (H N)=some rs ∧
      sourceLift C H N w=some (i,a) ∧ missed rs i a=true := by
  unfold activeResidual at h
  cases hd:activeMask (C N) (H N) with
  | none=>simp [hd] at h
  | some rs=>
    simp only [hd,Bool.and_eq_true,beq_iff_eq] at h
    rw [←h.2] at hv
    obtain ⟨i,a,he,hf⟩:=fromResidual_exact _ _ hv
    exact ⟨rs,i,a,rfl,by simp [sourceLift,hd,he,Bind.bind,Option.bind],hf⟩

/-- If saturation excludes this actual composed source-specific pair
routine eventually, the literal residual checker is eventually safe
against its original unary witness routine. -/
theorem saturation_transfer (C:Nat→List Raw)(H:Nat→Raw)(w:Nat→Raw)
    (safe:∃ T,∀ N≥T,∀ rs i a,
      activeMask (C N) (H N)=some rs→
      sourceLift C H N (w N)=some (i,a)→missed rs i a=false):
    ∃ T,∀ N≥T,∀ F,activeResidual (C N) (H N) F=true→val F (w N)=false := by
  obtain ⟨T,hT⟩:=safe
  refine ⟨T,?_⟩
  intro N hN F hr
  cases hv:val F (w N)
  · rfl
  · obtain ⟨rs,i,a,hs,he,hm⟩:=sourceLift_missed _ _ _ _ _ hr hv
    have hh:=hT N hN rs i a hs he
    rw [hm] at hh
    contradiction

/-- Exact reverse adapter: discard original negative receipt then any
missed pair lifts to the exact original residual checked by R. -/
theorem original_pack_to_mask (R:Checker)(N:Nat)(C:List Raw)(p:Pack)
    (hp:ValidPack R N C p)(i:Nat)(a:Raw)(hm:missed p.rows i a=true):
    activeMask C (maskEncode p.rows)=some p.rows ∧
    R N (residual (negativeRaws p)) p.receipt=true ∧
    val (residual (negativeRaws p)) (toResidual p.rows i a)=true := by
  have hv:positiveValid C p.rows=true:=(positiveValid_exact _ _).2 ⟨hp.1,hp.2.1,hp.2.2.1⟩
  have he:negativeRaws p≠[]:=by
    cases hr:p.rows[i]? with
    | none=>simp [missed,hr] at hm
    | some r=>
      simp only [missed,hr,Bool.and_eq_true] at hm
      have h:=neg_mem p r (List.mem_of_getElem? hr) (by simpa using hm.1)
      intro hn;rw [hn] at h;contradiction
  refine ⟨(activeMask_exact _ _).2 hv,hp.2.2.2 he,?_⟩
  exact toResidual_exact _ _ _ hm

#print axioms sourceMask_exact
#print axioms guardedCatalogue_exact
#print axioms sourceLift_missed
#print axioms saturation_transfer
#print axioms original_pack_to_mask
end ATG.PaperII.CensusESCov2710
