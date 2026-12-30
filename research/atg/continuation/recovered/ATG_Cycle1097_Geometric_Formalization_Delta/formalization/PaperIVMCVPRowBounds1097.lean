import PaperIVMCVPLocalRows1097

namespace ATG.PaperIVMCVPRowBounds1097
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVMCVPChartRead1096 ATG.PaperIVMCVPAssembly1096
open ATG.PaperIVMCVPRowSyntax1097 ATG.PaperIVMCVPRowLookup1097 ATG.PaperIVMCVPLocalRows1097 ATG.PaperIVMCVPAddress1097

theorem row_topological (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d k a b c tag:M.Num)
    (h:LayerRow M E G I g d k a b c tag):
    strict M k (rowCount M g d)∧M.le a k∧M.le b k∧c=suc M k∧M.le tag M.one:=by
  let s:=dataEnv E G I
  let F:=basic_facts M HV s
  have tagBound(p:Prop)(h:TagMatches M p tag):M.le tag M.one:=by
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact le_refl F _
    · exact F.B9 _
  obtain ⟨hc,h⟩:=h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨x,hx,rfl,rfl,rfl,hTag⟩|⟨z,hz,x,hx,rfl,rfl,rfl,hTag⟩|⟨z,hz,x,hx,t,ht,j,hj,rfl,hstep⟩
  · exact ⟨location_range HV s g d .zero True.intro,F.B9 _,F.B9 _,hc,F.B9 _⟩
  · exact ⟨location_range HV s g d (.initial x) hx,F.B9 _,F.B9 _,hc,tagBound _ hTag⟩
  · exact ⟨location_range HV s g d (.start z x) ⟨hz,hx⟩,F.B9 _,F.B9 _,hc,tagBound _ hTag⟩
  · have hj3:strict M j (nv M 3):=by rw [nv_suc (M:=M) 2];exact (F.B11 _ _).mp hj
    have hk:strict M (M.add (accAddr M g z x t) j) (rowCount M g d):=
      location_range HV s g d (.step z x t j) ⟨hz,hx,ht,hj3⟩
    have hacc:M.le (accAddr M g z x t) (M.add (accAddr M g z x t) j):=F.B8 _ _
    rcases hstep with ⟨_,hAnd⟩|⟨_,hOr⟩
    · rcases hAnd with ⟨rfl,⟨_,rfl,hMask⟩|⟨_,rfl,rfl⟩⟩
      · exact ⟨hk,hacc,le_trans F HV s _ _ _ (maskedWire_lt_acc HV s E g z x t b true ht hMask).1 hacc,hc,le_refl F _⟩
      · exact ⟨hk,le_refl F _,F.B9 _,hc,le_refl F _⟩
    · rcases hOr with ⟨hTag,rfl,hMask⟩|⟨rfl,rfl,rfl,rfl⟩
      · have htag:M.le tag M.one:=by
          rcases hTag with ⟨_,rfl⟩|⟨_,rfl⟩
          · exact F.B9 _
          · exact le_refl F _
        exact ⟨hk,hacc,le_trans F HV s _ _ _ (maskedWire_lt_acc HV s E g z x t b false ht hMask).1 hacc,hc,htag⟩
      · have h0:suc M M.zero=M.one:=zero_add F HV s _
        have h2:nv M 2=suc M M.one:=by rw [nv_suc (M:=M) 1,show nv M 1=M.one from zero_add F HV s _]
        have he:M.add (accAddr M g z x t) (nv M 2)=suc M (suc M (accAddr M g z x t)):=by
          rw [h2,F.B4,←h0,F.B4,F.B3]
        rw [he] at hk hc ⊢
        exact ⟨hk,le_suc F _ _ (le_refl F _),le_refl F _,hc,F.B9 _⟩

theorem row_bounds (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d:M.Num):
    RowsBounded M E G I g d (rowCount M g d) (rowCount M g d):=by
  let s:=dataEnv E G I
  let F:=basic_facts M HV s
  intro k a b c tag h
  obtain ⟨hk,ha,hb,hc,ht⟩:=row_topological M HV E G I g d k a b c tag h
  exact ⟨hk,le_trans F HV s _ _ _ ha hk.1,le_trans F HV s _ _ _ hb hk.1,hc.symm ▸ suc_le_of_strict F _ _ hk,ht⟩

theorem row_cover (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d:M.Num):
    RowsCover M E G I g d (rowCount M g d):=by
  let s:=dataEnv E G I
  let F:=basic_facts M HV s
  intro k hk
  obtain ⟨L,hL,hkey⟩:=location_coverage HV s g d k hk
  cases L with
  | zero =>
    change M.zero=k at hkey
    subst k
    exact ⟨M.zero,M.zero,suc M M.zero,M.zero,rfl,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  | initial x =>
    change strict M x g at hL
    change M.add M.one x=k at hkey
    subst k
    by_cases hi:M.bit x I
    · exact ⟨M.zero,M.zero,suc M (M.add M.one x),M.one,rfl,Or.inr (Or.inl ⟨x,hL,rfl,rfl,rfl,Or.inl ⟨hi,rfl⟩⟩)⟩
    · exact ⟨M.zero,M.zero,suc M (M.add M.one x),M.zero,rfl,Or.inr (Or.inl ⟨x,hL,rfl,rfl,rfl,Or.inr ⟨hi,rfl⟩⟩)⟩
  | start z x =>
    change strict M z d∧strict M x g at hL
    change blockM M g z x=k at hkey
    subst k
    by_cases hG:M.bit (pairM M (suc M z) x) G
    · exact ⟨M.zero,M.zero,suc M (blockM M g z x),M.one,rfl,
        Or.inr (Or.inr (Or.inl ⟨z,hL.1,x,hL.2,rfl,rfl,rfl,Or.inl ⟨hG,rfl⟩⟩))⟩
    · exact ⟨M.zero,M.zero,suc M (blockM M g z x),M.zero,rfl,
        Or.inr (Or.inr (Or.inl ⟨z,hL.1,x,hL.2,rfl,rfl,rfl,Or.inr ⟨hG,rfl⟩⟩))⟩
  | step z x t j =>
    change strict M z d∧strict M x g∧strict M t g∧strict M j (nv M 3) at hL
    change M.add (accAddr M g z x t) j=k at hkey
    subst k
    obtain ⟨hz,hx,ht,hj⟩:=hL
    have hj2:M.le j (nv M 2):=by rw [nv_suc (M:=M) 2] at hj;exact (F.B11 _ _).mpr hj
    let K:=M.add (accAddr M g z x t) j
    have mk(a b tag:M.Num)(h:(M.bit (pairM M (suc M z) x) G∧AndRow M E g z x t j K a b tag)∨
        (¬M.bit (pairM M (suc M z) x) G∧OrRow M E g z x t j a b tag)):
        LayerRow M E G I g d K a b (suc M K) tag :=
      ⟨rfl,Or.inr (Or.inr (Or.inr ⟨z,hz,x,hx,t,ht,j,hj2,rfl,h⟩))⟩
    by_cases hG:M.bit (pairM M (suc M z) x) G
    · by_cases hJ:j=M.zero
      · obtain ⟨b,hb⟩:=mask_exists M HV E g z x t true
        exact ⟨accAddr M g z x t,b,suc M K,M.one,mk _ _ _ (Or.inl ⟨hG,rfl,Or.inl ⟨hJ,rfl,hb⟩⟩)⟩
      · exact ⟨K,M.zero,suc M K,M.one,mk _ _ _ (Or.inl ⟨hG,rfl,Or.inr ⟨hJ,rfl,rfl⟩⟩)⟩
    · by_cases hJ:j=M.zero
      · obtain ⟨b,hb⟩:=mask_exists M HV E g z x t false
        exact ⟨accAddr M g z x t,b,suc M K,M.zero,mk _ _ _ (Or.inr ⟨hG,Or.inl ⟨Or.inl ⟨hJ,rfl⟩,rfl,hb⟩⟩)⟩
      · by_cases hJ1:j=M.one
        · obtain ⟨b,hb⟩:=mask_exists M HV E g z x t false
          exact ⟨accAddr M g z x t,b,suc M K,M.one,mk _ _ _ (Or.inr ⟨hG,Or.inl ⟨Or.inr ⟨hJ1,rfl⟩,rfl,hb⟩⟩)⟩
        · obtain ⟨v,hv,he⟩:=numeral_strict_exhaust F j 3 hj
          have hv2:v=2:=by
            have h01:nv M 1=M.one:=zero_add F HV s _
            have hv0:v≠0:=by intro h;subst v;exact hJ he
            have hv1:v≠1:=by intro h;subst v;exact hJ1 (he.trans h01)
            omega
          have he2:j=nv M 2:=he.trans (congrArg (nv M) hv2)
          exact ⟨suc M (accAddr M g z x t),suc M (suc M (accAddr M g z x t)),suc M K,M.zero,
            mk _ _ _ (Or.inr ⟨hG,Or.inr ⟨he2,rfl,rfl,rfl⟩⟩)⟩

#print axioms row_topological
#print axioms row_bounds
#print axioms row_cover
end ATG.PaperIVMCVPRowBounds1097
