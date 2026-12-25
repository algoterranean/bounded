import PaperIVBalancedGlueExact1084

namespace ATG.PaperIVBalanced1084
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083

def NextWF (M:Model) (r e:M.Num) (s:SEnv M) : Prop :=
  ∀ i,M.le i e→∃ v,M.le v r ∧ tableM M r i v (s 4) ∧
    ∀ v',M.le v' r→tableM M r i v' (s 4)→v'=v

theorem one_exhaust (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (g:M.Num) (hg:M.le g M.one) :
    g=M.zero ∨ g=M.one := by
  let F:=basic_facts M HV s
  have h1:nv M 1=M.one:=zero_add F HV s _
  rw [←h1] at hg
  obtain ⟨i,hi,he⟩:=numeral_exhaust F g 1 hg
  have ht:i=0 ∨ i=1:=by omega
  rcases ht with rfl|rfl
  · exact Or.inl he
  · exact Or.inr (he.trans h1)

theorem glue_old_triple (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m e z k a b c:M.Num) (h:GlueEmit M rp r m e z s q)
    (hk:strict M k m) (ha:M.le a rp) (hb:M.le b rp) (hc:M.le c rp) :
    Triple M rp k a b c q ↔ Triple M rp k a b c s := by
  unfold Triple
  rw [glue_old_table M HV s q rp r m e z k a 0 h hk ha (by decide),
      glue_old_table M HV s q rp r m e z k b 1 h hk hb (by decide),
      glue_old_table M HV s q rp r m e z k c 2 h hk hc (by decide)]

theorem glue_current_triple (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m e z i a b c:M.Num) (h:GlueEmit M rp r m e z s q)
    (hi:M.le i e) (ha:M.le a rp) (hb:M.le b rp) (hc:M.le c rp) :
    Triple M rp (glueRowM M m i M.zero e) a b c q ↔
      a=blockWireM M r M.zero i ∧ b=blockWireM M r M.one i ∧ c=z := by
  let F:=basic_facts M HV s
  unfold Triple
  rw [glue_new_table M HV s q rp r m e z i M.zero a 0 h hi (F.B9 _) ha (by decide),
      glue_new_table M HV s q rp r m e z i M.zero b 1 h hi (F.B9 _) hb (by decide),
      glue_new_table M HV s q rp r m e z i M.zero c 2 h hi (F.B9 _) hc (by decide)]
  simp [GlueRecipe,slot_zero_ne_one M HV s,suc,zero_add F HV s]

theorem glue_candidate_triple (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m e z i a b c:M.Num) (h:GlueEmit M rp r m e z s q)
    (hi:M.le i e) (ha:M.le a rp) (hb:M.le b rp) (hc:M.le c rp) :
    Triple M rp (glueRowM M m i M.one e) a b c q ↔
      (∃ v,M.le v r ∧ tableM M r i v (s 4) ∧ a=blockWireM M r M.zero v) ∧
        b=blockWireM M r (nv M 2) i ∧ c=z := by
  let F:=basic_facts M HV s
  unfold Triple
  rw [glue_new_table M HV s q rp r m e z i M.one a 0 h hi (le_refl F _) ha (by decide),
      glue_new_table M HV s q rp r m e z i M.one b 1 h hi (le_refl F _) hb (by decide),
      glue_new_table M HV s q rp r m e z i M.one c 2 h hi (le_refl F _) hc (by decide)]
  have h1:nv M 1=M.one:=zero_add F HV s _
  have h2:suc M M.one=nv M 2:=congrArg (suc M) h1.symm
  simp [GlueRecipe,Ne.symm (slot_zero_ne_one M HV s),h2]

theorem glue_WF (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m e z:M.Num) (hD:suc M rp=blockAreaM M r) (h:GlueEmit M rp r m e z s q)
    (he:M.le e r) (hz:M.le z rp) (hWF:GateWF M rp m s) (hNext:NextWF M r e s) :
    GateWF M rp (glueCountM M m e) q := by
  let F:=basic_facts M HV s
  have bw (g v:M.Num) (hg:M.le g (nv M 2)) (hv:M.le v r) : M.le (blockWireM M r g v) rp := by
    have hh:=block_wire_bound M HV s r g v hg hv; rw [←hD] at hh; exact (F.B11 _ _).mpr hh
  intro k hk
  rcases glue_rows_coverage M HV s m e k hk with ho|⟨g,hg,i,hi,rfl⟩
  · obtain ⟨a,b,c,ha,hb,hc,ht,hun⟩:=hWF k ho
    exact ⟨a,b,c,ha,hb,hc,(glue_old_triple M HV s q rp r m e z k a b c h ho ha hb hc).mpr ht,
      fun a' b' c' ha' hb' hc' ht'=>hun a' b' c' ha' hb' hc'
        ((glue_old_triple M HV s q rp r m e z k a' b' c' h ho ha' hb' hc').mp ht')⟩
  · have hir:=le_trans F HV s _ _ _ hi he
    have h0:=F.B9 (nv M 2)
    have h1:=slot_one_le_two M HV s
    rcases one_exhaust M HV s g hg with rfl|rfl
    · let a:=blockWireM M r M.zero i
      let b:=blockWireM M r M.one i
      have ha:=bw M.zero i h0 hir
      have hb:=bw M.one i h1 hir
      exact ⟨a,b,z,ha,hb,hz,(glue_current_triple M HV s q rp r m e z i a b z h hi ha hb hz).mpr ⟨rfl,rfl,rfl⟩,
        fun A B C hA hB hC ht=>(glue_current_triple M HV s q rp r m e z i A B C h hi hA hB hC).mp ht⟩
    · obtain ⟨v,hv,hsel,hun⟩:=hNext i hi
      let a:=blockWireM M r M.zero v
      let b:=blockWireM M r (nv M 2) i
      have ha:=bw M.zero v h0 hv
      have hb:=bw (nv M 2) i (le_refl F _) hir
      refine ⟨a,b,z,ha,hb,hz,(glue_candidate_triple M HV s q rp r m e z i a b z h hi ha hb hz).mpr
        ⟨⟨v,hv,hsel,rfl⟩,rfl,rfl⟩,?_⟩
      intro A B C hA hB hC ht
      obtain ⟨⟨v',hv',hsel',hea⟩,heb,hec⟩:=(glue_candidate_triple M HV s q rp r m e z i A B C h hi hA hB hC).mp ht
      exact ⟨by rw [hun v' hv' hsel'] at hea;exact hea,heb,hec⟩

theorem glue_uniform_compiler (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (rp r m e z:M.Num) (hD:suc M rp=blockAreaM M r) (he:M.le e r) (hz:M.le z rp)
    (hWF:GateWF M rp m s) (hNext:NextWF M r e s) :
    ∃ q,GlueEmit M rp r m e z s q ∧ GateWF M rp (glueCountM M m e) q := by
  obtain ⟨q,h⟩:=glue_tables_exist M HV rp r m e z s
  exact ⟨q,h,glue_WF M HV s q rp r m e z hD h he hz hWF hNext⟩

end ATG.PaperIVBalanced1084
