import PaperIIDescentJoin1073

/-! Exact common-region recurrence of the Rev941 common descent
theorem, in actual raw-word filters. The hypothesis noLeast is the
precise generator obstruction supplied by the anchor cofinality
criterion whenever no-total and its implementation hypotheses hold.
No stronger no-total theorem follows from P != NP alone. -/
namespace ATG.PaperII.CommonDescent1073
open Set Filter ConePackedFilter CommonRegion1072 RegionReduction1072
open DescentJoin1073 StrictCone1072
variable {I : Type} (F : Filter I) (G : Set (Set I))
    (FP : (I→Word)→Prop) (T : (I→Word→Word)→Prop)
    (gen : Nat→I→Word)

structure State where
  region : Set I
  anchor : I→Word
  pGuard : region∈G
  nonempty : live F region
  fpAnchor : FP anchor
  good : ∀ U : Ultrafilter I,(U : Filter I)≤F → region∈(U : Filter I) →
     neg U FP anchor ∧ ambient U anchor

def noLeast : Prop :=
  ∀ U : Ultrafilter I,(U : Filter I)≤F → ∀ a,FP a→neg U FP a→
    ∃ n,neg U FP (gen n) ∧ ¬Red U (guardPred G) T (gen n) a

def strictStep (a b : I→Word) (U : Ultrafilter I) : Prop :=
  Red U (guardPred G) T a b ∧ ¬Red U (guardPred G) T b a

theorem descent_step (S : State F G FP)
    (hg : (Set.univ : Set I)∈G)
    (hi : ∀ s∈G,∀ t∈G,s∩t∈G)
    (genFP : ∀ n,FP (gen n))
    (successFP : ∀ n t,FP t → {x | RawParser.verify (gen n x) (t x)=true}∈G)
    (dc : DisjClosure FP T)
    (rc : ReductionClosure (guardPred G) T)
    (hno : noLeast F G FP T gen) :
    ∃ S' : State F G FP, S'.region⊆S.region ∧
      (∃ n,S'.anchor = join S.anchor (gen n)) ∧
      ∀ U : Ultrafilter I,(U : Filter I)≤F → S'.region∈(U : Filter I) →
        strictStep G T S.anchor S'.anchor U := by
  obtain ⟨R,hR,hsub,hl,n,hn⟩ :=
    actual_region_refinement F G FP T S.anchor gen S.region S.pGuard S.nonempty hi successFP
      (fun U hU hS=>hno U hU S.anchor S.fpAnchor (S.good U hU hS).1)
  let a' := join S.anchor (gen n)
  have ha' : FP a' := dc.joinFP S.anchor (gen n) S.fpAnchor (genFP n)
  have good' : ∀ U : Ultrafilter I,(U : Filter I)≤F → R∈(U : Filter I) →
    neg U FP a' ∧ ambient U a' := by
    intro U hU hR'
    have hS := S.good U hU (Filter.mem_of_superset hR' hsub)
    have hN := hn U hU hR'
    exact ⟨join_negative FP T S.anchor (gen n) U dc S.fpAnchor (genFP n) hS.1 hN.1,
      join_ambient S.anchor (gen n) U hS.2⟩
  refine ⟨⟨R,a',hR,hl,ha',good'⟩,hsub,⟨n,rfl⟩,?_⟩
  intro U hU hR'
  exact join_strict FP T S.anchor (gen n) U G dc hg rc S.fpAnchor (genFP n) (hn U hU hR').2

/-- One fixed countable sequence of actual FP anchors, with a single
nonempty common region of actual ultrafilters. Every anchor remains
internally negative and ambient positive, and all adjacent degree
comparisons are strict throughout that whole region. -/
theorem actual_common_descent (S0 : State F G FP)
    (hg : (Set.univ : Set I)∈G)
    (hi : ∀ s∈G,∀ t∈G,s∩t∈G)
    (genFP : ∀ n,FP (gen n))
    (successFP : ∀ n t,FP t → {x | RawParser.verify (gen n x) (t x)=true}∈G)
    (dc : DisjClosure FP T)
    (rc : ReductionClosure (guardPred G) T)
    (hno : noLeast F G FP T gen) :
    ∃ (A : Nat→I→Word) (R : Nat→Set I) (K : Filter I),
      A 0=S0.anchor ∧ R 0=S0.region ∧
      (∀ n,FP (A n)) ∧ (∀ n,R n∈G) ∧ Antitone R ∧
      (∀ n,live F (R n)) ∧ K.NeBot ∧ K≤F ∧
      (∀ n,R n∈K) ∧
      (∀ n,∃ j,A (n+1)=join (A n) (gen j)) ∧
      (∀ U : Ultrafilter I,(U : Filter I)≤K →
        (∀ n,neg U FP (A n) ∧ ambient U (A n)) ∧
        ∀ n,strictStep G T (A n) (A (n+1)) U) ∧
      (∃ U : Ultrafilter I,(U : Filter I)≤K) := by
  classical
  let step := fun S=>descent_step F G FP T gen S hg hi genFP successFP dc rc hno
  let chain : Nat→State F G FP := Nat.rec S0 (fun _ S=>Classical.choose (step S))
  let A := fun n=>(chain n).anchor
  let R := fun n=>(chain n).region
  have desc : ∀ n,R (n+1)⊆R n := fun n=>(Classical.choose_spec (step (chain n))).1
  have anti : Antitone R := antitone_nat_of_succ_le desc
  let filters : Nat → Filter I := fun n=>F⊓Filter.principal (R n)
  let K := ⨅n,filters n
  have af : Antitone filters := fun a b hab=>inf_le_inf_left _ (Filter.principal_mono.mpr (anti hab))
  have hd : Directed (· ≥ ·) filters := fun a b=>
    ⟨max a b,af (le_max_left _ _),af (le_max_right _ _)⟩
  have hbot : K.NeBot :=
    Filter.iInf_neBot_of_directed' hd (fun n=>(chain n).nonempty)
  have hbelow : ∀ n,K≤filters n := fun n=>iInf_le _ n
  have hF : K≤F := (hbelow 0).trans inf_le_left
  have hmem : ∀ n,R n∈K := fun n=>Filter.le_principal_iff.mp ((hbelow n).trans inf_le_right)
  refine ⟨A,R,K,rfl,rfl,fun n=>(chain n).fpAnchor,fun n=>(chain n).pGuard,
    anti,fun n=>(chain n).nonempty,hbot,hF,hmem,?_,?_,Filter.exists_ultrafilter_iff.mpr hbot⟩
  · intro n
    exact (Classical.choose_spec (step (chain n))).2.1
  · intro U hU
    refine ⟨fun n=>(chain n).good U (hU.trans hF) (hU (hmem n)),?_⟩
    intro n
    exact (Classical.choose_spec (step (chain n))).2.2 U (hU.trans hF) (hU (hmem (n+1)))

#print axioms descent_step
#print axioms actual_common_descent
end ATG.PaperII.CommonDescent1073
