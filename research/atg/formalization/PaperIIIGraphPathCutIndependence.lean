import PaperIIIGraphModWitness
import PaperIIIGraphStandard
import GuardedSubpowerWholeTheory
import PaperIOrdinaryInterpreterTransfer

namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding
open ATG.GuardedAdviceSeedModel ATG.GuardedAdviceAppointment ATG.GuardedSquareSeed
open ATG.GuardedSubpowerDiagonal ATG.GuardedAdviceModClosure ATGPaperIIIModTheory
open PaperI.SubpowerAvoidance PaperI.AdviceGrant PaperI.AdviceTheory
open ATG.StandardV0 ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant PaperI.OrdinaryInterpreterTransfer
noncomputable section
set_option maxHeartbeats 2500000

theorem actual_graph_pathcut_joint_countermodel (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    ∃ G : AdviceSeed,G.m=p∧Satisfies (hull G) (theory p subpowerGuards)∧
      ∀ b n s,¬Holds (hull G) n s (pathOrCutFormula b) := by
  let H:=diagonalCap guardSample
  have hH:SubpowerCap H := diagonalCap_subpower guardSample guardSample_subpower
  obtain ⟨x,ts,hx,_,ha,hfail,_⟩:=sq_genuine_seed p q H (actual_square_finite p q hpq H hH) (fun _ _=>[])
  let G:=sqSeed p H x ts
  have hg:=sq_growth p H x ts hx ha
  have hm:0<G.m := (Fact.out : Nat.Prime p).pos
  have hcap : ∀ g,subpowerGuards g→CapAdequate G g := by
    intro g hg'
    exact adequate_of_envelope G hg g (chosenEnvelope g) (chosenEnvelope_correct g hg') (sq_cap_chosen p x ts hx g)
  have hT:=hull_satisfies_theory G hm subpowerGuards hcap
  have hV:=actual_satisfies_V0 G
  have hNo:=sq_omission p H (Fact.out:Nat.Prime q).pos x ts hx hfail
  refine ⟨G,rfl,hT,?_⟩
  intro b n s h
  exact hNo (path_or_cut_implies_mod (hull G) hV q (Fact.out:Nat.Prime q).pos b
    ((path_or_cut_sem _ _ _ _).mp h) (fun _=>namedNum G (sqRProg q)) (fun _=>inputStr G))

theorem actual_graph_pathcut_nonproof (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) (b : Bool) :
    ¬Provable (theory p subpowerGuards) (pathOrCutFormula b) := by
  obtain ⟨G,_,hT,hNo⟩:=actual_graph_pathcut_joint_countermodel p q hpq
  let n:NEnv (hull G):=fun _=>(hull G).zero
  let s:SEnv (hull G):=fun _=>defaultStr G
  exact countermodel_nonproof _ hT n s (hNo b n s)

def PathCutIndependent (T : Theory) : Prop :=
  ∀ b : Bool,¬Provable T (pathOrCutFormula b)∧¬Provable T (.not (pathOrCutFormula b))

theorem actual_graph_every_prime_independent (p : Nat) [Fact p.Prime] :
    PathCutIndependent (theory p subpowerGuards) := by
  intro b
  refine ⟨?_,?_⟩
  · by_cases hp:p=2
    · letI:Fact (Nat.Prime 3):=⟨by decide⟩
      exact actual_graph_pathcut_nonproof p 3 (by omega) b
    · letI:Fact (Nat.Prime 2):=⟨by decide⟩
      exact actual_graph_pathcut_nonproof p 2 hp b
  · let n:NEnv stdCanonical:=fun _=>stdCanonical.zero
    let s:SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof _ (std_satisfies_theory p (Fact.out:Nat.Prime p).pos subpowerGuards)
      n s (fun h=>h (standard_path_or_cut_literal b n s))

theorem pathcut_independent_proof_subset {T U : Theory}
    (hTU : ∀ p,T p→Provable U p) (hU : PathCutIndependent U) : PathCutIndependent T :=
  fun b=>⟨fun h=>(hU b).1 (derives_replace hTU h),fun h=>(hU b).2 (derives_replace hTU h)⟩

theorem pathcut_independent_axiom_subset {T U : Theory}
    (hTU : ∀ p,T p→U p) (hU : PathCutIndependent U) : PathCutIndependent T :=
  pathcut_independent_proof_subset (fun p h=>.axiomOf (hTU p h)) hU

theorem pathcut_anchored_union_independent (p : Nat) [Fact p.Prime] :
    PathCutIndependent (anchoredProperUnion p) :=
  pathcut_independent_proof_subset (anchoredProperUnion_axiom_subpower p) (actual_graph_every_prime_independent p)

theorem pathcut_anchored_stage_independent (p a d : Nat) [Fact p.Prime] (ha:0<a) (had:a<d) :
    PathCutIndependent (anchoredStage p a d) :=
  pathcut_independent_axiom_subset (anchoredStage_in_union p a d ha had) (pathcut_anchored_union_independent p)

theorem pathcut_bare_stage_independent (a d : Nat) (ha:0<a) (had:a<d) :
    PathCutIndependent (interpreterStage a d) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply pathcut_independent_axiom_subset _ (pathcut_anchored_stage_independent 2 a d ha had)
  intro p hp
  rcases hp with h|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem pathcut_V0_independent : PathCutIndependent V0.Axiom := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact pathcut_independent_axiom_subset (fun z hz=>show theory 2 subpowerGuards z from Or.inl hz)
    (actual_graph_every_prime_independent 2)

#print axioms actual_graph_pathcut_joint_countermodel
#print axioms actual_graph_pathcut_nonproof
#print axioms actual_graph_every_prime_independent
#print axioms pathcut_independent_proof_subset
#print axioms pathcut_independent_axiom_subset
#print axioms pathcut_anchored_union_independent
#print axioms pathcut_anchored_stage_independent
#print axioms pathcut_bare_stage_independent
#print axioms pathcut_V0_independent
end
end PaperIII.GraphCert
