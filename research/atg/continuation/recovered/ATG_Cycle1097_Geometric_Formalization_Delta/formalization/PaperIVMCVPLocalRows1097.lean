import PaperIVMCVPRowLookup1097
import PaperIVMCVPAddress1097

namespace ATG.PaperIVMCVPLocalRows1097
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVBalanced1082 ATG.PaperIVMCVPChartRead1096 ATG.PaperIVMCVPProjection1096
open ATG.PaperIVMCVPAssembly1096 ATG.PaperIVMCVPGateExtract1096
open ATG.PaperIVMCVPRowSyntax1097 ATG.PaperIVMCVPRowEmit1097 ATG.PaperIVMCVPRowLookup1097 ATG.PaperIVMCVPAddress1097
set_option maxHeartbeats 3000000

theorem mask_exists (M:Model)(HV:Satisfies M V0.Axiom)(E:M.Str)(g z x t:M.Num)(mode:Bool):
    ∃ b,MaskedWire M E g z x t b mode:=by
  let F:=basic_facts M HV (fun _=>E)
  by_cases he:edgeBit M E z x t
  · by_cases hz:z=M.zero
    · exact ⟨initM M t,Or.inl ⟨he,Or.inl ⟨hz,rfl⟩⟩⟩
    · obtain ⟨p,hp,h⟩:=F.B12 z hz
      exact ⟨finalM M g p t,Or.inl ⟨he,Or.inr ⟨p,hp,h,rfl⟩⟩⟩
  · exact ⟨if mode then M.zero else M.one,Or.inr ⟨he,rfl⟩⟩

theorem init_wire_suc (M:Model)(HV:Satisfies M V0.Axiom)(s:SEnv M)(x:M.Num):
    initM M x=suc M (M.add M.one x):=by
  let F:=basic_facts M HV s
  have h1:nv M 1=M.one:=zero_add F HV s _
  unfold initM
  rw [nv_suc (M:=M) 1,h1,suc_add F HV s]

theorem local_rows (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d r m:M.Num)(q:SEnv M)
    (he:Emit M E G I g d r m q)(hB:RowsBounded M E G I g d r m)(hU:RowsUnique M E G I g d):
    LayerRows M r m g d q E G I:=by
  let F:=basic_facts M HV q
  have row(k a b c:M.Num)(mode:Bool)(h:LayerRow M E G I g d k a b c (if mode then M.one else M.zero)):
      RowAt M r m q k a b c mode:=
    relation_rowAt M HV E G I g d r m q he hB hU k a b c mode h
  have h0:suc M M.zero=M.one:=zero_add F HV q _
  have h2:nv M 2=suc M M.one:=by rw [nv_suc (M:=M) 1,show nv M 1=M.one from zero_add F HV q _]
  have hn2:nv M 2≠M.zero:=by rw [h2];exact F.B1 _
  have hn1:M.one≠M.zero:=by rw [←h0];exact F.B1 _
  have h12:M.le M.one (nv M 2):=by rw [h2];exact le_suc F _ _ (le_refl F _)
  have step2(a:M.Num):M.add a (nv M 2)=suc M (suc M a):=by
    rw [h2,F.B4,←h0,F.B4,F.B3]
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply row M.zero M.zero M.zero M.one false
    exact ⟨h0.symm,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  · intro x hx
    constructor
    · intro hi
      apply row _ _ _ _ true
      exact ⟨init_wire_suc M HV q x,Or.inr (Or.inl ⟨x,hx,rfl,rfl,rfl,Or.inl ⟨hi,rfl⟩⟩)⟩
    · intro hi
      apply row _ _ _ _ false
      exact ⟨init_wire_suc M HV q x,Or.inr (Or.inl ⟨x,hx,rfl,rfl,rfl,Or.inr ⟨hi,rfl⟩⟩)⟩
  · intro z hz x hx
    constructor
    · intro hG
      apply row _ _ _ _ true
      exact ⟨rfl,Or.inr (Or.inr (Or.inl ⟨z,hz,x,hx,rfl,rfl,rfl,Or.inl ⟨hG,rfl⟩⟩))⟩
    · intro hG
      apply row _ _ _ _ false
      exact ⟨rfl,Or.inr (Or.inr (Or.inl ⟨z,hz,x,hx,rfl,rfl,rfl,Or.inr ⟨hG,rfl⟩⟩))⟩
  · intro z hz x hx hG t ht
    obtain ⟨b,hmask⟩:=mask_exists M HV E g z x t true
    let a:=accAddr M g z x t
    let b1:=suc M a
    let b2:=suc M b1
    have hfinal:=accAddr_successor HV q g z x t
    refine ⟨b,hmask,?_,?_,?_⟩
    · apply row _ _ _ _ true
      exact ⟨rfl,Or.inr (Or.inr (Or.inr ⟨z,hz,x,hx,t,ht,M.zero,F.B9 _,(F.B3 a).symm,
        Or.inl ⟨hG,rfl,Or.inl ⟨rfl,rfl,hmask⟩⟩⟩))⟩
    · apply row _ _ _ _ true
      exact ⟨rfl,Or.inr (Or.inr (Or.inr ⟨z,hz,x,hx,t,ht,M.one,h12,rfl,
        Or.inl ⟨hG,rfl,Or.inr ⟨hn1,rfl,rfl⟩⟩⟩))⟩
    · apply row _ _ _ _ true
      exact ⟨hfinal,Or.inr (Or.inr (Or.inr ⟨z,hz,x,hx,t,ht,nv M 2,le_refl F _,(step2 a).symm,
        Or.inl ⟨hG,rfl,Or.inr ⟨hn2,rfl,rfl⟩⟩⟩))⟩
  · intro z hz x hx hG t ht
    obtain ⟨b,hmask⟩:=mask_exists M HV E g z x t false
    let a:=accAddr M g z x t
    let b1:=suc M a
    let b2:=suc M b1
    have hfinal:=accAddr_successor HV q g z x t
    refine ⟨b,hmask,?_,?_,?_⟩
    · apply row _ _ _ _ false
      exact ⟨rfl,Or.inr (Or.inr (Or.inr ⟨z,hz,x,hx,t,ht,M.zero,F.B9 _,(F.B3 a).symm,
        Or.inr ⟨hG,Or.inl ⟨Or.inl ⟨rfl,rfl⟩,rfl,hmask⟩⟩⟩))⟩
    · apply row _ _ _ _ true
      exact ⟨rfl,Or.inr (Or.inr (Or.inr ⟨z,hz,x,hx,t,ht,M.one,h12,rfl,
        Or.inr ⟨hG,Or.inl ⟨Or.inr ⟨rfl,rfl⟩,rfl,hmask⟩⟩⟩))⟩
    · apply row _ _ _ _ false
      exact ⟨hfinal,Or.inr (Or.inr (Or.inr ⟨z,hz,x,hx,t,ht,nv M 2,le_refl F _,(step2 a).symm,
        Or.inr ⟨hG,Or.inr ⟨rfl,rfl,rfl,rfl⟩⟩⟩))⟩

#print axioms mask_exists
#print axioms init_wire_suc
#print axioms local_rows
end ATG.PaperIVMCVPLocalRows1097
