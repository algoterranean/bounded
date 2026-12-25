import PaperIIIGraphKonigSyntax
import PaperIIIGraphHallCountermodel
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding
open ATG.GuardedAdviceSeedModel ATG.GuardedAdviceAppointment ATG.GuardedSquareSeed
open ATG.GuardedSubpowerDiagonal ATG.GuardedAdviceModClosure ATGPaperIIIModTheory
open PaperI.SubpowerAvoidance PaperI.AdviceGrant PaperI.AdviceTheory
open ATG.StandardV0 ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant PaperI.OrdinaryInterpreterTransfer
open ATGPaperIIIV0Arith ATGPaperIIIV0Mod
noncomputable section
set_option maxHeartbeats 2500000

theorem konig_implies_mod (M : Model) (B : Satisfies M V0.Axiom) (q : Nat) (hq:0<q)
    (n : NEnv M) (s : SEnv M) (H:Holds M n s konigFormula) :
    Holds M n s (MOD q) := by
  let F:=basic_facts M B s
  let h:=nv M (q-1)
  obtain ⟨G,hLen,hK⟩:=match_graph F B s h (n 0) (s 0)
  obtain ⟨k,U,A,C,hA,hC⟩:=(konig_formula_sem _ _ _).mp H (target M h (n 0)) G hLen
  obtain ⟨Z,hZ⟩:=matching_cover_to_mod F B s hq hK hA hC
  refine ⟨Z,?_⟩
  change Eval M n (push Z s) (modMatrix q)
  rw [modMatrix,eval_subBound]
  exact (mod_semantics F q hq _ _).mpr hZ

theorem actual_graph_konig_joint_countermodel (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    ∃ G : AdviceSeed,G.m=p∧Satisfies (hull G) (theory p subpowerGuards)∧
      ∀ b n s,¬Holds (hull G) n s (pathOrCutFormula b)∧¬Holds (hull G) n s (hallFormula b)∧¬Holds (hull G) n s konigFormula := by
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
  intro b n s
  refine ⟨?_,?_,?_⟩
  · intro h
    exact hNo (path_or_cut_implies_mod (hull G) hV q (Fact.out:Nat.Prime q).pos b
      ((path_or_cut_sem _ _ _ _).mp h) (fun _=>namedNum G (sqRProg q)) (fun _=>inputStr G))
  · intro h
    have hHall: Holds (hull G) (fun _=>namedNum G (sqRProg q)) (fun _=>inputStr G) (hallFormula b) := by
      apply (hall_formula_sem _ _ _ _).mpr
      exact (hall_formula_sem _ _ _ _).mp h
    exact hNo (hall_implies_mod (hull G) hV q (Fact.out:Nat.Prime q).pos b _ _ hHall)

  · intro h
    have hK: Holds (hull G) (fun _=>namedNum G (sqRProg q)) (fun _=>inputStr G) konigFormula := by
      apply (konig_formula_sem _ _ _).mpr
      exact (konig_formula_sem _ _ _).mp h
    exact hNo (konig_implies_mod (hull G) hV q (Fact.out:Nat.Prime q).pos _ _ hK)

theorem konig_nonproof (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    ¬Provable (theory p subpowerGuards) konigFormula := by
  obtain ⟨G,_,hT,hNo⟩:=actual_graph_konig_joint_countermodel p q hpq
  let n:NEnv (hull G):=fun _=>(hull G).zero
  let s:SEnv (hull G):=fun _=>defaultStr G
  exact countermodel_nonproof _ hT n s (hNo false n s).2.2

#print axioms konig_implies_mod
#print axioms actual_graph_konig_joint_countermodel
#print axioms konig_nonproof
end
end PaperIII.GraphCert
