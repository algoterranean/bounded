import PaperIVMCVPFold1096
import TV0ActualPair
namespace ATG.PaperIVMCVPProjection1096
open ATG.TwoSorted FullFormula ATG.MonotoneTV0 ATG.GuardedResourcePrograms
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVMCVPFold1096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
def affineBit (M:Model)(W:M.Str)(b c t:M.Num):Prop := M.bit (M.add b (M.mul c t)) W
def affineProjection : Formula := (bit (add (free 1) (mul (free 2) (free 0))) 0) 0
theorem affine_project (M:Model)(HV:Satisfies M V0.Axiom)(W:M.Str)(b c g:M.Num):
    ∃ Z,∀ u,M.le u g→(M.bit u Z↔affineBit M W b c u) :=by
  let s:SEnv M:=fun _=>W
  let n:NEnv M:=pairEnv b c
  let F:=basic_facts M HV s
  obtain ⟨Z,_,h⟩:=comprehension_of_satisfies M HV affineProjection n s (suc M g)
  refine ⟨Z,?_⟩
  intro u hu
  simpa [affineProjection,affineBit,bit,add,mul,free,Eval,evalTerm,push,pairEnv,n,s] using h u ((F.B11 _ _).mp hu)
def edgeBit (M:Model)(E:M.Str)(z x u:M.Num):Prop := M.bit (pairM M (pairM M z u) x) E
def layerPairE (a b:E):E:=fun d=>pairT (a d) (b d)
def layerEdgeProjection : Formula := (bit (layerPairE (layerPairE (free 1) (free 0)) (free 2)) 0) 0
theorem layer_edge_project (M:Model)(HV:Satisfies M V0.Axiom)(E:M.Str)(z x g:M.Num):
    ∃ Z,∀ u,M.le u g→(M.bit u Z↔edgeBit M E z x u) :=by
  let s:SEnv M:=fun _=>E
  let n:NEnv M:=pairEnv z x
  let F:=basic_facts M HV s
  obtain ⟨Z,_,h⟩:=comprehension_of_satisfies M HV layerEdgeProjection n s (suc M g)
  refine ⟨Z,?_⟩
  intro u hu
  simpa [layerEdgeProjection,edgeBit,bit,layerPairE,pairT_model,free,Eval,evalTerm,push,pairEnv,n,s] using h u ((F.B11 _ _).mp hu)
/-- Local AND-gate fold extracted from actual affine-addressed chart vector and the literal layered edge word; all auxiliary strings are built by V0. -/
theorem model_affine_and (M:Model)(HV:Satisfies M V0.Axiom)(W E:M.Str)
    (ab ac vb vc z x g:M.Num)
    (hzero:affineBit M W ab ac M.zero)
    (hstep:∀ t,strict M t g→(affineBit M W ab ac (suc M t)↔
      affineBit M W ab ac t∧(edgeBit M E z x t→affineBit M W vb vc t))) :
    affineBit M W ab ac g↔∀ u,strict M u g→edgeBit M E z x u→affineBit M W vb vc u :=by
  let F:=basic_facts M HV (fun _=>W)
  obtain ⟨A,ha⟩:=affine_project M HV W ab ac g
  obtain ⟨V,hv⟩:=affine_project M HV W vb vc g
  obtain ⟨Ed,he⟩:=layer_edge_project M HV E z x g
  have hzero':M.bit M.zero A:=(ha _ (F.B9 _)).mpr hzero
  have hstep'(t:M.Num)(ht:strict M t g):
      M.bit (suc M t) A↔M.bit t A∧(M.bit t Ed→M.bit t V):=by
    rw [ha _ (suc_le_of_strict F _ _ ht),ha _ ht.1,he _ ht.1,hv _ ht.1]
    exact hstep t ht
  have h:=model_and_fold M HV g A Ed V hzero' hstep'
  unfold AndPrefix at h
  constructor
  · intro hbit u hu hed
    exact (hv u hu.1).mp (h.mp ((ha g (le_refl F g)).mpr hbit) u hu ((he u hu.1).mpr hed))
  · intro hp
    exact (ha g (le_refl F g)).mp (h.mpr (fun u hu hed=>(hv u hu.1).mpr (hp u hu ((he u hu.1).mp hed))))
theorem model_affine_or (M:Model)(HV:Satisfies M V0.Axiom)(W E:M.Str)
    (ab ac vb vc z x g:M.Num)
    (hzero:¬affineBit M W ab ac M.zero)
    (hstep:∀ t,strict M t g→(affineBit M W ab ac (suc M t)↔
      affineBit M W ab ac t∨(edgeBit M E z x t∧affineBit M W vb vc t))) :
    affineBit M W ab ac g↔∃ u,strict M u g∧edgeBit M E z x u∧affineBit M W vb vc u :=by
  let F:=basic_facts M HV (fun _=>W)
  obtain ⟨A,ha⟩:=affine_project M HV W ab ac g
  obtain ⟨V,hv⟩:=affine_project M HV W vb vc g
  obtain ⟨Ed,he⟩:=layer_edge_project M HV E z x g
  have hzero':¬M.bit M.zero A:=fun h=>hzero ((ha _ (F.B9 _)).mp h)
  have hstep'(t:M.Num)(ht:strict M t g):
      M.bit (suc M t) A↔M.bit t A∨(M.bit t Ed∧M.bit t V):=by
    rw [ha _ (suc_le_of_strict F _ _ ht),ha _ ht.1,he _ ht.1,hv _ ht.1]
    exact hstep t ht
  have h:=model_or_fold M HV g A Ed V hzero' hstep'
  unfold OrPrefix at h
  constructor
  · intro hbit
    obtain ⟨u,hu,hed,hval⟩:=h.mp ((ha g (le_refl F g)).mpr hbit)
    exact ⟨u,hu,(he u hu.1).mp hed,(hv u hu.1).mp hval⟩
  · rintro ⟨u,hu,hed,hval⟩
    exact (ha g (le_refl F g)).mp (h.mpr ⟨u,hu,(he u hu.1).mpr hed,(hv u hu.1).mpr hval⟩)
#print axioms affine_project
#print axioms layer_edge_project
#print axioms model_affine_and
#print axioms model_affine_or
end ATG.PaperIVMCVPProjection1096
