import PaperIVMCVPAddress1097
import PaperIVMCVPRowSyntax1097
namespace ATG.PaperIVMCVPRowUnique1097
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVMCVPChartRead1096 ATG.PaperIVMCVPAssembly1096 ATG.PaperIVMCVPProjection1096
open ATG.PaperIVMCVPAddress1097 ATG.PaperIVMCVPRowSyntax1097
set_option maxHeartbeats 3000000
variable {M:Model} (HV:Satisfies M V0.Axiom) (s:SEnv M)
include HV s
theorem prevWire_total (g z t:M.Num):∃ b,PrevWire M g z t b := by
  let F:=basic_facts M HV s
  by_cases h:z=M.zero
  · exact ⟨initM M t,Or.inl ⟨h,rfl⟩⟩
  · obtain ⟨p,hp,he⟩:=F.B12 z h
    exact ⟨finalM M g p t,Or.inr ⟨p,hp,he,rfl⟩⟩
theorem prevWire_unique (g z t b b':M.Num)(hb:PrevWire M g z t b)(hb':PrevWire M g z t b'):
    b=b' := by
  let F:=basic_facts M HV s
  rcases hb with ⟨hz,he⟩|⟨p,hp,he,hb⟩ <;> rcases hb' with ⟨hz',he'⟩|⟨p',hp',he',hb'⟩
  · exact he.trans he'.symm
  · exact False.elim (F.B1 p' (he'.trans hz))
  · exact False.elim (F.B1 p (he.trans hz'))
  · have h:=F.B2 p p' (he.trans he'.symm)
    subst p'
    exact hb.trans hb'.symm
theorem maskedWire_total (E:M.Str)(g z x t:M.Num)(mode:Bool):
    ∃ b,MaskedWire M E g z x t b mode := by
  by_cases h:edgeBit M E z x t
  · obtain ⟨b,hb⟩:=prevWire_total HV s g z t
    exact ⟨b,Or.inl ⟨h,hb⟩⟩
  · exact ⟨if mode then M.zero else M.one,Or.inr ⟨h,rfl⟩⟩
theorem maskedWire_unique (E:M.Str)(g z x t b b':M.Num)(mode:Bool)
    (hb:MaskedWire M E g z x t b mode)(hb':MaskedWire M E g z x t b' mode): b=b' := by
  rcases hb with ⟨he,hp⟩|⟨hn,hb⟩ <;> rcases hb' with ⟨he',hp'⟩|⟨hn',hb'⟩
  · exact prevWire_unique HV s g z t b b' hp hp'
  · exact False.elim (hn' he)
  · exact False.elim (hn he')
  · exact hb.trans hb'.symm

omit HV s in
theorem tag_matches_unique (p:Prop)(tag tag':M.Num)
    (h:TagMatches M p tag)(h':TagMatches M p tag'):tag'=tag := by
  rcases h with ⟨hp,he⟩|⟨hn,he⟩ <;> rcases h' with ⟨hp',he'⟩|⟨hn',he'⟩
  · exact he'.trans he.symm
  · exact False.elim (hn' hp)
  · exact False.elim (hn hp')
  · exact he'.trans he.symm
theorem and_row_unique (E:M.Str)(g z x t j k a b tag a' b' tag':M.Num)
    (h:AndRow M E g z x t j k a b tag)(h':AndRow M E g z x t j k a' b' tag'):
    a'=a ∧ b'=b ∧ tag'=tag := by
  obtain ⟨htag,h⟩:=h
  obtain ⟨htag',h'⟩:=h'
  refine ⟨?_,?_,htag'.trans htag.symm⟩
  all_goals
    rcases h with ⟨hj,ha,hb⟩|⟨hj,ha,hb⟩ <;> rcases h' with ⟨hj',ha',hb'⟩|⟨hj',ha',hb'⟩
  · exact ha'.trans ha.symm
  · exact False.elim (hj' hj)
  · exact False.elim (hj hj')
  · exact ha'.trans ha.symm
  · exact maskedWire_unique HV s E g z x t b' b true hb' hb
  · exact False.elim (hj' hj)
  · exact False.elim (hj hj')
  · exact hb'.trans hb.symm
theorem or_row_unique (E:M.Str)(g z x t j a b tag a' b' tag':M.Num)
    (h:OrRow M E g z x t j a b tag)(h':OrRow M E g z x t j a' b' tag'):
    a'=a ∧ b'=b ∧ tag'=tag := by
  let F:=basic_facts M HV s
  have h1:nv M 1=M.one:=zero_add F HV s _
  have h02:M.zero≠nv M 2:=nv_ne F 0 2 (by decide)
  have h12:M.one≠nv M 2:=by rw [←h1];exact nv_ne F 1 2 (by decide)
  rcases h with ⟨hj,ha,hb⟩|⟨hj,htag,ha,hb⟩ <;> rcases h' with ⟨hj',ha',hb'⟩|⟨hj',htag',ha',hb'⟩
  · refine ⟨ha'.trans ha.symm,maskedWire_unique HV s E g z x t b' b false hb' hb,?_⟩
    rcases hj with ⟨he,ht⟩|⟨he,ht⟩ <;> rcases hj' with ⟨he',ht'⟩|⟨he',ht'⟩
    · exact ht'.trans ht.symm
    · exact False.elim (positive_one HV s (he'.symm.trans he))
    · exact False.elim (positive_one HV s (he.symm.trans he'))
    · exact ht'.trans ht.symm
  · rcases hj with ⟨he,_⟩|⟨he,_⟩
    · exact False.elim (h02 (he.symm.trans hj'))
    · exact False.elim (h12 (he.symm.trans hj'))
  · rcases hj' with ⟨he,_⟩|⟨he,_⟩
    · exact False.elim (h02 (he.symm.trans hj))
    · exact False.elim (h12 (he.symm.trans hj))
  · exact ⟨ha'.trans ha.symm,hb'.trans hb.symm,htag'.trans htag.symm⟩

def RowPayload (M:Model)(E G I:M.Str)(g k:M.Num)(L:RowLocation M)(a b tag:M.Num):Prop :=
  match L with
  | .zero => a=M.zero ∧ b=M.zero ∧ tag=M.zero
  | .initial x => a=M.zero ∧ b=M.zero ∧ TagMatches M (M.bit x I) tag
  | .start z x => a=M.zero ∧ b=M.zero ∧ TagMatches M (M.bit (pairM M (suc M z) x) G) tag
  | .step z x t j =>
    (M.bit (pairM M (suc M z) x) G∧AndRow M E g z x t j k a b tag)∨
    (¬M.bit (pairM M (suc M z) x) G∧OrRow M E g z x t j a b tag)
theorem layer_row_location (E G I:M.Str)(g d k a b c tag:M.Num)
    (h:LayerRow M E G I g d k a b c tag):
    c=suc M k ∧ ∃ L:RowLocation M, LocValid M g d L ∧ LocKey M g L=k ∧ RowPayload M E G I g k L a b tag := by
  let F:=basic_facts M HV s
  obtain ⟨hc,h⟩:=h
  refine ⟨hc,?_⟩
  rcases h with ⟨hk,ha,hb,ht⟩|⟨x,hx,hk,ha,hb,ht⟩|⟨z,hz,x,hx,hk,ha,hb,ht⟩|⟨z,hz,x,hx,t,ht,j,hj,hk,hbody⟩
  · exact ⟨.zero,True.intro,hk.symm,⟨ha,hb,ht⟩⟩
  · exact ⟨.initial x,hx,hk.symm,⟨ha,hb,ht⟩⟩
  · exact ⟨.start z x,⟨hz,hx⟩,hk.symm,⟨ha,hb,ht⟩⟩
  · exact ⟨.step z x t j,⟨hz,hx,ht,(F.B11 _ _).mp hj⟩,hk.symm,hbody⟩
theorem payload_unique (E G I:M.Str)(g k:M.Num)(L:RowLocation M)(a b tag a' b' tag':M.Num)
    (h:RowPayload M E G I g k L a b tag)(h':RowPayload M E G I g k L a' b' tag'):
    a'=a ∧ b'=b ∧ tag'=tag := by
  cases L with
  | zero =>
    exact ⟨h'.1.trans h.1.symm,h'.2.1.trans h.2.1.symm,h'.2.2.trans h.2.2.symm⟩
  | initial x =>
    exact ⟨h'.1.trans h.1.symm,h'.2.1.trans h.2.1.symm,tag_matches_unique _ _ _ h.2.2 h'.2.2⟩
  | start z x =>
    exact ⟨h'.1.trans h.1.symm,h'.2.1.trans h.2.1.symm,tag_matches_unique _ _ _ h.2.2 h'.2.2⟩
  | step z x t j =>
    rcases h with ⟨hg,h⟩|⟨hg,h⟩ <;> rcases h' with ⟨hg',h'⟩|⟨hg',h'⟩
    · exact and_row_unique HV s _ _ _ _ _ _ _ _ _ _ _ _ _ h h'
    · exact False.elim (hg' hg)
    · exact False.elim (hg hg')
    · exact or_row_unique HV s _ _ _ _ _ _ _ _ _ _ _ _ h h'
theorem layer_rows_unique (E G I:M.Str)(g d k a b c tag a' b' c' tag':M.Num)
    (h:LayerRow M E G I g d k a b c tag)(h':LayerRow M E G I g d k a' b' c' tag'):
    a'=a ∧ b'=b ∧ c'=c ∧ tag'=tag := by
  obtain ⟨hc,L,hL,hk,hp⟩:=layer_row_location HV s _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨hc',R,hR,hk',hp'⟩:=layer_row_location HV s _ _ _ _ _ _ _ _ _ _ h'
  have he:=location_injective HV s g d L R hL hR (hk.trans hk'.symm)
  subst R
  obtain ⟨ha,hb,ht⟩:=payload_unique HV s E G I g k L a b tag a' b' tag' hp hp'
  exact ⟨ha,hb,hc'.trans hc.symm,ht⟩
end ATG.PaperIVMCVPRowUnique1097

