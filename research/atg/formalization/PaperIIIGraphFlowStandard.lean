import PaperIIIFlowStdAdapter1073
import PaperIIIGraphFlowPathPack
import PaperIIIGraphFlowSentence
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATGPaperIIIV0Arith PaperI.RelDFA
open FlowStd
noncomputable section
set_option maxHeartbeats 3000000

theorem standard_flow_max : FlowMax stdCanonical := by
  intro m s t E G
  change Nat at m s t
  let S : Fin m:=⟨s,Nat.lt_of_le_of_ne G.1.1.1 G.1.1.2⟩
  let T : Fin m:=⟨t,Nat.lt_of_le_of_ne G.1.2.1.1 G.1.2.1.2⟩
  have hn:NoEnds (relOf m E) S T:=
    ⟨fun u=>G.2.2.1 _ ⟨u.isLt.le,u.isLt.ne⟩,fun u=>G.2.2.2 _ ⟨u.isLt.le,u.isLt.ne⟩⟩
  have hst:S≠T:=fun he=>G.2.1 (congrArg Fin.val he)
  obtain ⟨F,C,v,hF,hS,hT,hCap⟩:=standard_maxflow (relOf m E) S T hn hst
  obtain ⟨A,O,I,hA⟩:=flow_pack E S T F v hF
  obtain ⟨D,X,Y,hD⟩:=cut_pack E S T C v hS hT hCap
  exact ⟨v,A,O,I,D,X,Y,hA,hD⟩

theorem standard_flow_aug : FlowAug stdCanonical := by
  intro m s t v E A O I G H
  change Nat at m s t v
  let S : Fin m:=⟨s,Nat.lt_of_le_of_ne G.1.1.1 G.1.1.2⟩
  let T : Fin m:=⟨t,Nat.lt_of_le_of_ne G.1.2.1.1 G.1.2.1.2⟩
  have hn:NoEnds (relOf m E) S T:=
    ⟨fun u=>G.2.2.1 _ ⟨u.isLt.le,u.isLt.ne⟩,fun u=>G.2.2.2 _ ⟨u.isLt.le,u.isLt.ne⟩⟩
  have hst:S≠T:=fun he=>G.2.1 (congrArg Fin.val he)
  have hF:=flow_unpack E A O I S T v H
  rcases standard_augment_or_cut (relOf m E) (relOf m A) S T v hn hst hF with ⟨l,f,hL,hWalk,hSimple⟩|⟨C,hS,hT,hCap⟩
  · let env : SEnv stdCanonical:=fun _=>E
    have hV:=std_satisfies_V0
    let F':=basic_facts stdCanonical hV env
    obtain ⟨R,hR⟩:=residual_graph F' hV env m E A
    have hWalk' : StdWalk (fun u w=>row stdCanonical m u.val w.val R) S T l f := by
      refine ⟨hWalk.1,hWalk.2.1,?_⟩
      intro i hi
      exact (hR.2 _ _ ⟨(f i).isLt.le,(f i).isLt.ne⟩ ⟨(f (i+1)).isLt.le,(f (i+1)).isLt.ne⟩).mpr (hWalk.2.2 i hi)
    obtain ⟨Z,hZ⟩:=standard_simple_path_pack m l S T R f hL hWalk' hSimple
    exact Or.inl ⟨R,l,Z,hR,hZ⟩
  · exact Or.inr (cut_pack E S T C v hS hT hCap)

theorem standard_flow_literal (b : Bool) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s (if b then flowAugFormula else flowMaxFormula) := by
  cases b
  · exact (flow_max_sem _ _ _).mpr standard_flow_max
  · exact (flow_aug_sem _ _ _).mpr standard_flow_aug

#print axioms standard_flow_max
#print axioms standard_flow_aug
#print axioms standard_flow_literal
end
end PaperIII.GraphCert
