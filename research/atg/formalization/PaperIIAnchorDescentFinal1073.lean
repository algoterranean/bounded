import PaperIIAnchorNativeInterfaces1073

namespace ATG.PaperII.AnchorDescentFinal1073
open Set Filter ConePackedFilter RegionReduction1072 CommonRegion1072
open CommonDescent1073 DescentJoin1073 StrictCone1072 HardCommonDescent1073
open AnchorCofinalLCC1073 AnchorBadTrace1073 AnchorNegativeTrace1073 AnchorNativeInterfaces1073
open HardAnchor1072
variable (G : Set (Set Word)) (FP : (Word→Word)→Prop) (T : (Word→Word→Word)→Prop)

/-- The paper's generator no-least obstruction is now a consequence
of the actual encoded negative checker, conditional on its standard
fixed-routine closure and absence of LCC for that checker. -/
theorem noLeast_hard_of_native_noLCC
    (native : NativeClosure G FP T)
    (enumerates : ∀ w,FP w→∃ j,H j=w)
    (genFP : ∀ j,FP (H j))
    (app : ∀ {t h},T t→FP h→FP (fun x=>t x (h x)))
    (noLCC : ∀ U : Ultrafilter Word,(U : Filter Word)≤(hardBasis FP).filter →
      ∀ A : PCMEnum.Routine,¬LCC (large U) H H RawParser.verify (R A)) :
    CommonDescent1073.noLeast (hardBasis FP).filter G FP T H := by
  intro U hu a hfp hneg
  by_contra hn
  have hcofinal : ∀ i,neg U FP (H i)→Red U (guardPred G) T (H i) a := by
    intro i hi
    by_contra hr
    exact hn ⟨i,hi,hr⟩
  obtain ⟨j,hj⟩:=enumerates a hfp
  let A:=PCMEnum.routineAt j
  have ha : acon A=a:=hj
  have htail:∀ n,{x | n<x.length}∈(U : Filter Word):=(hard_region_all FP U hu).1
  exact noLCC U hu A (concrete_anchor_lcc G FP T U A htail native enumerates genFP app
    (ha.symm ▸ hneg) (fun i hi=>ha.symm ▸ hcofinal i hi))

/-- Exact common descent under the named actual native checker closure
and no-LCC hypothesis. Nonexistence of a terminal-total model must
still be connected to the checker via an actual compiler in arbitrary
raw-word hulls. No bare P != NP independence is inferred. -/
theorem hard_common_descent_native (dummy : Word) (hid : FP id)
    (hg : (Set.univ : Set Word)∈G)
    (noSolver : NoUniformSearch RawParser.verify FP)
    (portfolioFP : ∀ l,(∀ h∈l,FP h)→FP (runPortfolio RawParser.verify dummy l))
    (hardwire : ∀ h : Word→Word,∀ n : Nat,FP h →
      ∃ h',FP h' ∧
      (∀ x,x.length≤n → (∃ w,RawParser.verify x w=true)→RawParser.verify x (h' x)=true) ∧
      (∀ x,n<x.length→h' x=h x))
    (hi : ∀ s∈G,∀ t∈G,s∩t∈G)
    (enumerates : ∀ w,FP w→∃ j,H j=w)
    (genFP : ∀ j,FP (H j))
    (successFP : ∀ n t,FP t→{x | RawParser.verify (H n x) (t x)=true}∈G)
    (dc : DisjClosure FP T)
    (rc : ReductionClosure (guardPred G) T)
    (native : NativeClosure G FP T)
    (app : ∀ {t h},T t→FP h→FP (fun x=>t x (h x)))
    (noLCC : ∀ U : Ultrafilter Word,(U : Filter Word)≤(hardBasis FP).filter →
      ∀ A : PCMEnum.Routine,¬LCC (large U) H H RawParser.verify (R A)) :
    ∃ (A : Nat→Word→Word) (R : Nat→Set Word) (K : Filter Word),
       A 0=id ∧ R 0=Set.univ ∧ (∀ n,FP (A n)) ∧
       (∀ n,R n∈G) ∧ Antitone R ∧ (∀ n,live (hardBasis FP).filter (R n)) ∧
       K.NeBot ∧ K≤(hardBasis FP).filter ∧ (∀ n,R n∈K) ∧
       (∀ n,∃ j,A (n+1)=join (A n) (H j)) ∧
       (∀ U : Ultrafilter Word,(U : Filter Word)≤K →
         (∀ m,{x | m<x.length}∈(U : Filter Word)) ∧
         (∀ n,neg U FP (A n) ∧ ambient U (A n)) ∧
         (∀ n,strictStep G T (A n) (A (n+1)) U)) ∧
       ∃ U : Ultrafilter Word,(U : Filter Word)≤K :=
  hard_common_descent G FP T H dummy hid hg noSolver portfolioFP hardwire hi genFP successFP
    dc rc (noLeast_hard_of_native_noLCC G FP T native enumerates genFP app noLCC)

#print axioms noLeast_hard_of_native_noLCC
#print axioms hard_common_descent_native
end ATG.PaperII.AnchorDescentFinal1073
