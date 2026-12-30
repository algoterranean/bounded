import PaperIVMCVPProjection1096
import PaperIVMCVPChartRead1096
namespace ATG.PaperIVMCVPLayerBridge1096
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIBitGuardModel
open ATG.PaperIVMCVPProjection1096 ATG.PaperIVMCVPChartRead1096
set_option maxHeartbeats 2000000
/-- Every predecessor layer is an actual affine slice of the chart. -/
theorem previous_layer_affine (M:Model)(HV:Satisfies M V0.Axiom)(W:M.Str)(g z:M.Num):
    ∃ b c,∀ x,ChartRead M W g z x↔affineBit M W b c x :=by
  let s:SEnv M:=fun _=>W
  let F:=basic_facts M HV s
  by_cases hz:z=M.zero
  · subst z
    refine ⟨nv M 2,M.one,?_⟩
    intro x
    rw [chart_read_initial M HV W g x]
    unfold initM affineBit
    rw [one_mul F HV s]
  · obtain ⟨t,_,ht⟩:=F.B12 z hz
    subst z
    let A:=M.add M.one g
    let S:=spanM M g
    let B:=M.mul (M.mul t g) S
    refine ⟨M.add (M.add A B) S,S,?_⟩
    intro x
    rw [chart_read_successor M HV W g t x]
    unfold finalM blockM affineBit
    change M.bit (M.add (M.add A (M.mul (M.add (M.mul t g) x) S)) S) W ↔
      M.bit (M.add (M.add (M.add A B) S) (M.mul S x)) W
    rw [add_mul F HV s,mul_comm F HV s x S]
    change M.bit (M.add (M.add A (M.add B (M.mul S x))) S) W ↔
      M.bit (M.add (M.add (M.add A B) S) (M.mul S x)) W
    rw [←add_assoc F HV s A B,add_assoc F HV s (M.add A B) (M.mul S x) S,
      add_comm F HV s (M.mul S x) S,←add_assoc F HV s (M.add A B) S (M.mul S x)]
def accBit (M:Model)(W:M.Str)(g z x t:M.Num):Prop :=
  affineBit M W (suc M (blockM M g z x)) (nv M 3) t
theorem acc_initial (M:Model)(HV:Satisfies M V0.Axiom)(W:M.Str)(g z x:M.Num):
    accBit M W g z x M.zero↔M.bit (suc M (blockM M g z x)) W :=by
  let F:=basic_facts M HV (fun _=>W)
  unfold accBit affineBit
  rw [F.B5,F.B3]
theorem acc_final (M:Model)(HV:Satisfies M V0.Axiom)(W:M.Str)(g z x:M.Num):
    accBit M W g z x g↔M.bit (finalM M g z x) W :=by
  let s:SEnv M:=fun _=>W
  let F:=basic_facts M HV s
  unfold accBit affineBit finalM spanM suc
  rw [add_assoc F HV s]
theorem chart_and_layer (M:Model)(HV:Satisfies M V0.Axiom)(W E:M.Str)(g z x:M.Num)
    (hzero:accBit M W g z x M.zero)
    (hstep:∀ t,strict M t g→(accBit M W g z x (suc M t)↔
      accBit M W g z x t∧(edgeBit M E z x t→ChartRead M W g z t))) :
    M.bit (finalM M g z x) W↔∀ u,strict M u g→edgeBit M E z x u→ChartRead M W g z u :=by
  obtain ⟨b,c,hbc⟩:=previous_layer_affine M HV W g z
  have hs(t:M.Num)(ht:strict M t g):
      accBit M W g z x (suc M t)↔accBit M W g z x t∧(edgeBit M E z x t→affineBit M W b c t):=by
    rw [←hbc t]
    exact hstep t ht
  have h:=model_affine_and M HV W E (suc M (blockM M g z x)) (nv M 3) b c z x g hzero hs
  exact (acc_final M HV W g z x).symm.trans
    (h.trans ⟨fun h u hu he=>(hbc u).mpr (h u hu he),fun h u hu he=>(hbc u).mp (h u hu he)⟩)
theorem chart_or_layer (M:Model)(HV:Satisfies M V0.Axiom)(W E:M.Str)(g z x:M.Num)
    (hzero:¬accBit M W g z x M.zero)
    (hstep:∀ t,strict M t g→(accBit M W g z x (suc M t)↔
      accBit M W g z x t∨(edgeBit M E z x t∧ChartRead M W g z t))) :
    M.bit (finalM M g z x) W↔∃ u,strict M u g∧edgeBit M E z x u∧ChartRead M W g z u :=by
  obtain ⟨b,c,hbc⟩:=previous_layer_affine M HV W g z
  have hs(t:M.Num)(ht:strict M t g):
      accBit M W g z x (suc M t)↔accBit M W g z x t∨(edgeBit M E z x t∧affineBit M W b c t):=by
    rw [←hbc t]
    exact hstep t ht
  have h:=model_affine_or M HV W E (suc M (blockM M g z x)) (nv M 3) b c z x g hzero hs
  exact (acc_final M HV W g z x).symm.trans
    (h.trans ⟨fun ⟨u,hu,he,hv⟩=>⟨u,hu,he,(hbc u).mpr hv⟩,fun ⟨u,hu,he,hv⟩=>⟨u,hu,he,(hbc u).mp hv⟩⟩)
theorem full_chart_step_to_mcvp (M:Model)(HV:Satisfies M V0.Axiom)(g d:M.Num)(E G I W:M.Str)
    (hInit:∀ x,strict M x g→(M.bit (initM M x) W↔M.bit x I))
    (hZero:∀ z,strict M z d→∀ x,strict M x g→
      (accBit M W g z x M.zero↔M.bit (pairM M (suc M z) x) G))
    (hAndStep:∀ z,strict M z d→∀ x,strict M x g→M.bit (pairM M (suc M z) x) G→
      ∀ t,strict M t g→(accBit M W g z x (suc M t)↔
      accBit M W g z x t∧(edgeBit M E z x t→ChartRead M W g z t)))
    (hOrStep:∀ z,strict M z d→∀ x,strict M x g→¬M.bit (pairM M (suc M z) x) G→
      ∀ t,strict M t g→(accBit M W g z x (suc M t)↔
      accBit M W g z x t∨(edgeBit M E z x t∧ChartRead M W g z t))):
    ∃ Y,MCVPView M g d E G I Y :=by
  exact chart_to_mcvp_view M HV g d E G I W hInit
    (fun z hz x hx hG=>chart_and_layer M HV W E g z x ((hZero z hz x hx).mpr hG) (hAndStep z hz x hx hG))
    (fun z hz x hx hG=>chart_or_layer M HV W E g z x (fun h=>hG ((hZero z hz x hx).mp h)) (hOrStep z hz x hx hG))
#print axioms previous_layer_affine
#print axioms acc_initial
#print axioms acc_final
#print axioms chart_and_layer
#print axioms chart_or_layer
#print axioms full_chart_step_to_mcvp
end ATG.PaperIVMCVPLayerBridge1096
