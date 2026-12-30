import GraphModelRec2701
namespace ATG.PAResearch.L2701
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2693
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

theorem precGraph_total {f g:Nat→Nat} {F:StandardGraph f} {G:StandardGraph g}
    (hf:ModelTotal F) (hg:ModelTotal G):ModelTotal (precGraph F G):=by
  intro A P
  obtain ⟨f',hf'⟩:=hf A P
  obtain ⟨g',hg'⟩:=hg A P
  let r:A.α→A.α→A.α:=fun z n=>Classical.choose (rec_rel_total_unique A P hf' hg' z n)
  have hr (z n y:A.α):RecRel A P f' g' z n y↔y=r z n:=by
    have hh:=Classical.choose_spec (rec_rel_total_unique A P hf' hg' z n)
    exact ⟨hh.2 y,fun h=>h.symm ▸ hh.1⟩
  refine ⟨fun n=>r (unpairVal A P n).1 (unpairVal A P n).2,?_⟩
  intro ρ
  change (∃z n,feval A (push n (push z ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,pairAt_model_value,recAt_model A P hf' hg']
  change (∃z n,ρ 0=pairVal A z n∧RecRel A P f' g' z n (ρ 1))↔_
  constructor
  · rintro ⟨z,n,he,h⟩
    rw [he,unpair_pairVal]
    exact (hr z n _).mp h
  · intro h
    exact ⟨(unpairVal A P (ρ 0)).1,(unpairVal A P (ρ 0)).2,(pair_unpairVal A P _).symm,(hr _ _ _).mpr h⟩

-- Strong graph existence: the same literal formula has standard exact
-- interpretation and total unique output in every genuine PA model.
theorem actual_PR_total_graph (f:Nat→Nat) (h:Nat.Primrec f):
    ∃G:StandardGraph f,ModelTotal G:=by
  induction h with
  | zero=>exact ⟨zeroGraph,zeroGraph_total⟩
  | succ=>exact ⟨succGraph,succGraph_total⟩
  | left=>exact ⟨leftGraph,leftGraph_total⟩
  | right=>exact ⟨rightGraph,rightGraph_total⟩
  | pair hf hg ihf ihg=>
    obtain ⟨F,hF⟩:=ihf;obtain ⟨G,hG⟩:=ihg;exact ⟨pairGraph F G,pairGraph_total hF hG⟩
  | comp hf hg ihf ihg=>
    obtain ⟨F,hF⟩:=ihf;obtain ⟨G,hG⟩:=ihg;exact ⟨compGraph F G,compGraph_total hF hG⟩
  | prec hf hg ihf ihg=>
    obtain ⟨F,hF⟩:=ihf;obtain ⟨G,hG⟩:=ihg;exact ⟨precGraph F G,precGraph_total hF hG⟩

#print axioms precGraph_total
#print axioms actual_PR_total_graph
end ATG.PAResearch.L2701
