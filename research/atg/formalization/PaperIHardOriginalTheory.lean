import PaperIHardProperUnion
import PaperIHardOriginalLower

/-! Assemble the exact originally quantified lower sentence, including
both legal and invalid native-code branches and no supplied F/a/O
projection variables, on the SAME hard matching advice seed. The
standard-side native polynomial-time search-to-decision reduction is
recorded separately as the hypothesis of the final semantic corollary. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedSubpowerDiagonal
open ATG.CoordinateResourcePrograms (getS)
open PaperI.AdviceTheory PaperI.OrdinaryVerifier PaperI.OrdinaryInterpreterTransfer
open PaperI.Native PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 2500000

def Theta : FullFormula := .not OrdinaryTDecFormula
def bridgeStatement (d : Nat) : FullFormula := .implies Theta (OriginalLower d)

theorem actual_hard_original_subpower_model :
    ∃ G : AdviceSeed,G.m=1 ∧ Satisfies (hull G) (theory 1 subpowerGuards) ∧
      (∀ ν s,¬Holds (hull G) ν s OrdinaryUDecFormula ∧ Holds (hull G) ν s Theta) ∧
      (∀ d≥2,∀ ν s,¬Holds (hull G) ν s (OriginalLower d)) := by
  obtain ⟨a,x,ts,hx,hlen,hb,ho,hT,hU,hL⟩:=actual_hard_subpower_seed
  let host : HardPoint→Nat:=fun x=>2^((a+2)*x.t)
  let G:=hardAdviceSeed 1 hardCap host (fun x=>joined x.layout) HardPoint.metadata x ts
  have hmeta (i j : Nat) (hj:j<9) :
      nr G (.advice j) i=((x i).metadata).getD j 0 :=
    reserved_named_metadata 1 hardCap host (fun x=>joined x.layout) HardPoint.metadata 9 x ts (fun _=>rfl) hj i
  have hcode : ∀ i,sr G codeProg i=marked (x i).layout := by
    intro i
    change getS (runA 1 hardCap (host (x i)) (joined (x i).layout) (G.advice i) codeProg)=_
    exact codeProg_exact _ _ _ _ _ (hmeta i 0 (by decide))
  refine ⟨G,rfl,hT,fun ν s=>⟨(hU ν s).1,(hU ν s).2⟩,?_⟩
  intro d hd ν s
  exact hull_refutes_original_lower G (fun i=>(x i).t) (fun i=>(x i).next) (fun i=>(x i).layout)
    (fun _=>rfl) (Filter.Eventually.of_forall fun i=>(x i).ht)
    (Filter.Eventually.of_forall fun i=>(x i).next_lt) ho d hd
    codeProg (.advice 2) (.advice 3) (.advice 4) (.advice 5)
    (Filter.Eventually.of_forall hcode)
    (Filter.Eventually.of_forall fun i=>⟨hmeta i 2 (by decide),hmeta i 3 (by decide),hmeta i 4 (by decide),hmeta i 5 (by decide)⟩)
    ν s

theorem original_hard_proper_union_model :
    ∃ G : AdviceSeed,G.m=1 ∧ Satisfies (hull G) (theory 1 subpowerGuards) ∧
      Satisfies (hull G) (anchoredProperUnion 1) ∧ Satisfies (hull G) bareProperUnion ∧
      (∀ a d,0<a→a<d→Satisfies (hull G) (ATGPaperIIIInterpreterSchedule.interpreterStage a d)) ∧
      (∀ ν s,¬Holds (hull G) ν s OrdinaryUDecFormula ∧ Holds (hull G) ν s Theta) ∧
      (∀ d≥2,∀ ν s,¬Holds (hull G) ν s (OriginalLower d)) := by
  obtain ⟨G,hm,hT,hU,hL⟩:=actual_hard_original_subpower_model
  have hA : Satisfies (hull G) (anchoredProperUnion 1) := by
    intro z hz n s
    exact theorem_sound (anchoredProperUnion_axiom_subpower 1 z hz) _ hT n s
  have hB : Satisfies (hull G) bareProperUnion:=fun z hz=>hA z (bareProperUnion_subset z hz)
  exact ⟨G,hm,hT,hA,hB,fun a d ha hd z hz=>hB z (bare_stage_subset a d ha hd z hz),hU,hL⟩

theorem original_subpower_joint_nonproof (d : Nat) (hd:2≤d) :
    ¬Provable (theory 1 subpowerGuards) (OriginalLower d) ∧
    ¬Provable (theory 1 subpowerGuards) (bridgeStatement d) := by
  obtain ⟨G,hm,hT,hU,hL⟩:=actual_hard_original_subpower_model
  let n : NEnv (hull G):=fun _=>(hull G).zero
  let s : SEnv (hull G):=fun _=>defaultStr G
  exact ⟨countermodel_nonproof _ hT n s (hL d hd n s),
    countermodel_nonproof _ hT n s (fun h=>hL d hd n s (h (hU n s).2))⟩

theorem original_bare_union_joint_nonproof (d : Nat) (hd:2≤d) :
    ¬Provable bareProperUnion (OriginalLower d) ∧
    ¬Provable bareProperUnion (bridgeStatement d) := by
  have H:=original_subpower_joint_nonproof d hd
  have hsub : ∀ z,bareProperUnion z→Provable (theory 1 subpowerGuards) z :=
    fun z hz=>anchoredProperUnion_axiom_subpower 1 z (bareProperUnion_subset z hz)
  exact ⟨fun p=>H.1 (derives_replace hsub p),fun p=>H.2 (derives_replace hsub p)⟩

/-- Standard semantics suffices for the other nonproof direction.
This is not a claim that a native compiler proving the semantic
search-to-decision implication has already been mechanized. -/
theorem original_lower_independent_if_standard (d : Nat) (hd:2≤d)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical)
    (hs:Holds stdCanonical n s (OriginalLower d)) :
    ¬Provable (theory 1 subpowerGuards) (OriginalLower d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (OriginalLower d)) :=
  ⟨(original_subpower_joint_nonproof d hd).1,
    fun p=>theorem_sound p _ (std_satisfies_theory 1 (by decide) subpowerGuards) n s hs⟩

theorem original_bridge_independent_if_standard (d : Nat) (hd:2≤d)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical)
    (hs:Holds stdCanonical n s (bridgeStatement d)) :
    ¬Provable (theory 1 subpowerGuards) (bridgeStatement d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (bridgeStatement d)) :=
  ⟨(original_subpower_joint_nonproof d hd).2,
    fun p=>theorem_sound p _ (std_satisfies_theory 1 (by decide) subpowerGuards) n s hs⟩

theorem original_bridge_of_standard_reduction (d : Nat) (hd:2≤d)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical)
    (hReduction:¬Holds stdCanonical n s (OriginalLower d)→Holds stdCanonical n s OrdinaryTDecFormula) :
    ¬Provable (theory 1 subpowerGuards) (bridgeStatement d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (bridgeStatement d)) := by
  apply original_bridge_independent_if_standard d hd n s
  intro h
  by_contra hn
  exact h (hReduction hn)

theorem original_bare_union_independent_if_standard (d : Nat) (hd:2≤d)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical)
    (hL:Holds stdCanonical n s (OriginalLower d))
    (hB:Holds stdCanonical n s (bridgeStatement d)) :
    (¬Provable bareProperUnion (OriginalLower d) ∧ ¬Provable bareProperUnion (.not (OriginalLower d))) ∧
    (¬Provable bareProperUnion (bridgeStatement d) ∧ ¬Provable bareProperUnion (.not (bridgeStatement d))) := by
  have h1:=original_lower_independent_if_standard d hd n s hL
  have h2:=original_bridge_independent_if_standard d hd n s hB
  have hsub : ∀ z,bareProperUnion z→Provable (theory 1 subpowerGuards) z :=
    fun z hz=>anchoredProperUnion_axiom_subpower 1 z (bareProperUnion_subset z hz)
  exact ⟨⟨fun p=>h1.1 (derives_replace hsub p),fun p=>h1.2 (derives_replace hsub p)⟩,
    ⟨fun p=>h2.1 (derives_replace hsub p),fun p=>h2.2 (derives_replace hsub p)⟩⟩

theorem original_bare_stage_independent_if_standard (d a b : Nat) (hd:2≤d) (ha:0<a) (hab:a<b)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical)
    (hL:Holds stdCanonical n s (OriginalLower d))
    (hB:Holds stdCanonical n s (bridgeStatement d)) :
    (¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (OriginalLower d) ∧
      ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (.not (OriginalLower d))) ∧
    (¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (bridgeStatement d) ∧
      ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (.not (bridgeStatement d))) := by
  have h:=original_bare_union_independent_if_standard d hd n s hL hB
  have hsub := bare_stage_subset a b ha hab
  exact ⟨⟨fun p=>h.1.1 (derives_mono hsub p),fun p=>h.1.2 (derives_mono hsub p)⟩,
    ⟨fun p=>h.2.1 (derives_mono hsub p),fun p=>h.2.2 (derives_mono hsub p)⟩⟩

#print axioms actual_hard_original_subpower_model
#print axioms original_hard_proper_union_model
#print axioms original_subpower_joint_nonproof
#print axioms original_bare_union_joint_nonproof
#print axioms original_lower_independent_if_standard
#print axioms original_bridge_independent_if_standard
#print axioms original_bridge_of_standard_reduction
#print axioms original_bare_union_independent_if_standard
#print axioms original_bare_stage_independent_if_standard
end
end PaperI.HardNative
