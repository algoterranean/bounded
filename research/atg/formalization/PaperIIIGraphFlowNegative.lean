import PaperIIIGraphFlowMod
import PaperIIIGraphFlowResidual
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem residue_cut_positive {h n v : M.Num} {X E C D Y : M.Str}
    (K:∀ u w,strict M u (size M h n)→strict M w (size M h n)→
      (row M (size M h n) u w E↔ResidueEdge M h n X u w))
    (H:CutValid M (size M h n) M.zero (target M h n) v E C D Y) :
    strict M M.zero v := by
  by_contra hN
  apply no_layer_cut F B S (b:=false) K
  refine ⟨H.1,H.2.1,H.2.2.1,?_⟩
  intro u w hu hw hU hE
  by_contra hW
  exact hN (positive_cut_of_crossing F B S H hu hw hE hU hW)

theorem flowmax_mod {q : Nat} (hq:0<q) (H:FlowMax M) (n : M.Num) (X : M.Str) :
    ∃ Z,ModSem M q n X Z := by
  let h:=nv M (q-1)
  obtain ⟨E,hG,hK⟩:=residue_graph F B S h n X false
  have hF:=residue_graph_flow_valid F B S hG hK
  obtain ⟨v,A,O,I,C,D,Y,hA,hC⟩:=H _ _ _ E hF
  have hv:=residue_cut_positive F B S hK hC
  exact flow_to_mod F B S hq hK (positive_flow_support F B S hF hA hv)

theorem flowaug_mod {q : Nat} (hq:0<q) (H:FlowAug M) (n : M.Num) (X : M.Str) :
    ∃ Z,ModSem M q n X Z := by
  let h:=nv M (q-1)
  obtain ⟨E,hG,hK⟩:=residue_graph F B S h n X false
  have hF:=residue_graph_flow_valid F B S hG hK
  obtain ⟨A,O,I,hA,hZero⟩:=zero_flow F B S hF
  rcases H _ _ _ _ _ _ _ _ hF hA with ⟨R,l,Z,hR,hZ⟩|⟨C,D,Y,hC⟩
  · have hR' : ∀ u w,strict M u (size M h n)→strict M w (size M h n)→
      (row M (size M h n) u w R↔ResidueEdge M h n X u w) := by
      intro u w hu hw
      rw [hR.2 _ _ hu hw,hK _ _ hu hw]
      exact ⟨fun H=>H.elim And.left (fun h=>False.elim (hZero _ _ hw hu h)),
        fun h=>Or.inl ⟨h,hZero _ _ hu hw⟩⟩
    exact path_to_mod F B S hq (b:=false) hR' hZ
  · exact False.elim ((residue_cut_positive F B S hK hC).2 rfl)

#print axioms residue_cut_positive
#print axioms flowmax_mod
#print axioms flowaug_mod
end
end PaperIII.GraphCert
