import PaperIVBalancedGlueWF1084

namespace ATG.PaperIVBalanced1084
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P

def Linked (M:Model) (r e:M.Num) (s:SEnv M) (W:M.Str) : Prop :=
  (∀ i,M.le i e→(M.bit (blockWireM M r M.zero i) W ↔ M.bit (blockWireM M r M.one i) W)) ∧
  (∀ i,M.le i e→∀ v,M.le v r→tableM M r i v (s 4)→
    (M.bit (blockWireM M r M.zero v) W ↔ M.bit (blockWireM M r (nv M 2) i) W))

theorem old_gate_sem (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m e z k a b c:M.Num) (h:GlueEmit M rp r m e z s q) (hk:strict M k m) (W:M.Str) :
    GateSem M k a b c q W ↔ GateSem M k a b c s W := by
  unfold GateSem
  have ht:=glue_old_tag M HV s q rp r m e z k h hk
  by_cases hb:M.bit k (s 3)
  · simp [hb,ht.mpr hb]
  · have hb':¬M.bit k (q 3):=fun h=>hb (ht.mp h)
    simp [hb,hb']

theorem new_gate_sem (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m e z g i a b:M.Num) (h:GlueEmit M rp r m e z s q)
    (hi:M.le i e) (hg:M.le g M.one) (W:M.Str) (hz:¬M.bit z W) :
    GateSem M (glueRowM M m i g e) a b z q W ↔ (M.bit a W ↔ M.bit b W) := by
  simp [GateSem,glue_new_tag M HV s q rp r m e z g i h hi hg,hz,Xor]
  tauto

theorem glue_witness_iff (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m e z:M.Num) (hD:suc M rp=blockAreaM M r) (h:GlueEmit M rp r m e z s q)
    (he:M.le e r) (hz:M.le z rp) (hNext:NextWF M r e s)
    (W:M.Str) (hz0:¬M.bit z W) :
    GateWitness M rp (glueCountM M m e) q W ↔ GateWitness M rp m s W ∧ Linked M r e s W := by
  let F:=basic_facts M HV s
  have bw (g v:M.Num) (hg:M.le g (nv M 2)) (hv:M.le v r) : M.le (blockWireM M r g v) rp := by
    have hh:=block_wire_bound M HV s r g v hg hv; rw [←hD] at hh; exact (F.B11 _ _).mpr hh
  have h0:=F.B9 (nv M 2)
  have h1:=slot_one_le_two M HV s
  constructor
  · rintro ⟨hl,hv⟩
    refine ⟨⟨hl,?_⟩,?_,?_⟩
    · intro k hk a b c ha hb hc htr
      exact (old_gate_sem M HV s q rp r m e z k a b c h hk W).mp
        (hv k (glue_old_row_bound M HV s m e k hk) a b c ha hb hc
          ((glue_old_triple M HV s q rp r m e z k a b c h hk ha hb hc).mpr htr))
    · intro i hi
      have hir:=le_trans F HV s _ _ _ hi he
      let a:=blockWireM M r M.zero i
      let b:=blockWireM M r M.one i
      have ha:=bw M.zero i h0 hir
      have hb:=bw M.one i h1 hir
      exact (new_gate_sem M HV s q rp r m e z M.zero i a b h hi (F.B9 _) W hz0).mp
        (hv _ (glue_row_bound M HV s m e i M.zero hi (F.B9 _)) a b z ha hb hz
          ((glue_current_triple M HV s q rp r m e z i a b z h hi ha hb hz).mpr ⟨rfl,rfl,rfl⟩))
    · intro i hi v hv' hs
      have hir:=le_trans F HV s _ _ _ hi he
      let a:=blockWireM M r M.zero v
      let b:=blockWireM M r (nv M 2) i
      have ha:=bw M.zero v h0 hv'
      have hb:=bw (nv M 2) i (le_refl F _) hir
      exact (new_gate_sem M HV s q rp r m e z M.one i a b h hi (le_refl F _) W hz0).mp
        (hv _ (glue_row_bound M HV s m e i M.one hi (le_refl F _)) a b z ha hb hz
          ((glue_candidate_triple M HV s q rp r m e z i a b z h hi ha hb hz).mpr ⟨⟨v,hv',hs,rfl⟩,rfl,rfl⟩))
  · rintro ⟨⟨hl,hv⟩,hcur,hnext⟩
    refine ⟨hl,?_⟩
    intro k hk a b c ha hb hc htr
    rcases glue_rows_coverage M HV s m e k hk with ho|⟨g,hg,i,hi,rfl⟩
    · exact (old_gate_sem M HV s q rp r m e z k a b c h ho W).mpr
        (hv k ho a b c ha hb hc ((glue_old_triple M HV s q rp r m e z k a b c h ho ha hb hc).mp htr))
    · rcases one_exhaust M HV s g hg with rfl|rfl
      · obtain ⟨hae,hbe,hce⟩:=(glue_current_triple M HV s q rp r m e z i a b c h hi ha hb hc).mp htr
        rw [hae,hbe,hce]
        exact (new_gate_sem M HV s q rp r m e z M.zero i _ _ h hi hg W hz0).mpr (hcur i hi)
      · obtain ⟨⟨v,hv',hsel,hae⟩,hbe,hce⟩:=(glue_candidate_triple M HV s q rp r m e z i a b c h hi ha hb hc).mp htr
        rw [hae,hbe,hce]
        exact (new_gate_sem M HV s q rp r m e z M.one i _ _ h hi hg W hz0).mpr (hnext i hi v hv' hsel)
end
end ATG.PaperIVBalanced1084
