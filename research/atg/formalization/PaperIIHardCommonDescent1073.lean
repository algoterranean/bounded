import PaperIICommonDescent1073

namespace ATG.PaperII.HardCommonDescent1073
open Set Filter ConePackedFilter CommonRegion1072 RegionReduction1072
open DescentJoin1073 StrictCone1072 CommonDescent1073 HardAnchor1072
variable (G : Set (Set Word)) (FP : (Word→Word)→Prop)
    (T : (Word→Word→Word)→Prop) (gen : Nat→Word→Word)

theorem hard_region_all (U : Ultrafilter Word)
    (hU : (U : Filter Word)≤(hardBasis FP).filter) :
    (∀ n,{x | n<x.length}∈(U : Filter Word)) ∧
    neg U FP id ∧ ambient U id := by
  let A:=hardBasis FP
  refine ⟨?_,?_,?_⟩
  · intro n
    apply hU
    exact Filter.mem_of_superset (A.mem_filter_of_mem (show hardSlice n [] ∈ A from
      ⟨n,[],by simp,rfl⟩)) (fun _ h=>h.1)
  · intro t ht
    apply hU
    apply Filter.mem_of_superset (A.mem_filter_of_mem (show hardSlice 0 [t]∈A from
      ⟨0,[t],by simpa using ht,rfl⟩))
    intro x hx
    cases hv : RawParser.verify x (t x)
    · exact hv
    · exact False.elim (hx.2.2 t (by simp) hv)
  · apply hU
    exact Filter.mem_of_superset (A.mem_filter_of_mem (show hardSlice 0 []∈A from
      ⟨0,[],by simp,rfl⟩)) (fun _ h=>h.2.1)

theorem initial_state (dummy : Word) (hid : FP id)
    (hg : (Set.univ : Set Word)∈G)
    (noSolver : NoUniformSearch RawParser.verify FP)
    (portfolioFP : ∀ l,(∀ h∈l,FP h)→FP (runPortfolio RawParser.verify dummy l))
    (hardwire : ∀ h : Word→Word,∀ n : Nat,FP h →
      ∃ h',FP h' ∧
      (∀ x,x.length≤n → (∃ w,RawParser.verify x w=true)→RawParser.verify x (h' x)=true) ∧
      (∀ x,n<x.length→h' x=h x)) :
    ∃ S:State (hardBasis FP).filter G FP,S.region=Set.univ ∧ S.anchor=id := by
  have hbot:=hardBasis_neBot FP dummy noSolver portfolioFP hardwire
  have hl : live (hardBasis FP).filter (Set.univ : Set Word) := by
    simpa [live] using hbot
  exact ⟨⟨Set.univ,id,hg,hl,hid,fun U hU _=>(hard_region_all FP U hU).2⟩,rfl,rfl⟩

/-- The same actual hard input region supplies a common family of
infinite descending anchors rooted at the original marked input. -/
theorem hard_common_descent (dummy : Word) (hid : FP id)
    (hg : (Set.univ : Set Word)∈G)
    (noSolver : NoUniformSearch RawParser.verify FP)
    (portfolioFP : ∀ l,(∀ h∈l,FP h)→FP (runPortfolio RawParser.verify dummy l))
    (hardwire : ∀ h : Word→Word,∀ n : Nat,FP h →
      ∃ h',FP h' ∧
      (∀ x,x.length≤n → (∃ w,RawParser.verify x w=true)→RawParser.verify x (h' x)=true) ∧
      (∀ x,n<x.length→h' x=h x))
    (hi : ∀ s∈G,∀ t∈G,s∩t∈G)
    (genFP : ∀ n,FP (gen n))
    (successFP : ∀ n t,FP t→{x | RawParser.verify (gen n x) (t x)=true}∈G)
    (dc : DisjClosure FP T)
    (rc : ReductionClosure (guardPred G) T)
    (hno : CommonDescent1073.noLeast (hardBasis FP).filter G FP T gen) :
    ∃ (A : Nat→Word→Word) (R : Nat→Set Word) (K : Filter Word),
       A 0=id ∧ R 0=Set.univ ∧ (∀ n,FP (A n)) ∧
       (∀ n,R n∈G) ∧ Antitone R ∧ (∀ n,live (hardBasis FP).filter (R n)) ∧
       K.NeBot ∧ K≤(hardBasis FP).filter ∧ (∀ n,R n∈K) ∧
       (∀ n,∃ j,A (n+1)=join (A n) (gen j)) ∧
       (∀ U : Ultrafilter Word,(U : Filter Word)≤K →
         (∀ m,{x | m<x.length}∈(U : Filter Word)) ∧
         (∀ n,neg U FP (A n) ∧ ambient U (A n)) ∧
         (∀ n,strictStep G T (A n) (A (n+1)) U)) ∧
       ∃ U : Ultrafilter Word,(U : Filter Word)≤K := by
  obtain ⟨S0,hs,ha⟩:=initial_state G FP dummy hid hg noSolver portfolioFP hardwire
  obtain ⟨A,R,K,hA,hR,hfp,hg',hanti,hlive,hbot,hK,hmem,hjoin,hall,hU⟩:=
    actual_common_descent (hardBasis FP).filter G FP T gen S0 hg hi genFP successFP dc rc hno
  refine ⟨A,R,K,hA.trans ha,hR.trans hs,hfp,hg',hanti,hlive,hbot,hK,hmem,hjoin,?_,hU⟩
  intro U hu
  exact ⟨(hard_region_all FP U (hu.trans hK)).1,hall U hu⟩

#print axioms hard_region_all
#print axioms initial_state
#print axioms hard_common_descent
end ATG.PaperII.HardCommonDescent1073
