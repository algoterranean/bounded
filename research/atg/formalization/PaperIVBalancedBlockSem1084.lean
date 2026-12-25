import PaperIVBalancedGlueSem1084

namespace ATG.PaperIVBalanced1084
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P

def BlockGate (M:Model) (r g k a b c:M.Num) (s:SEnv M) (W:M.Str) : Prop :=
  if M.bit k (which s g 3) then
    (M.bit (blockWireM M r g c) W ↔ M.bit (blockWireM M r g a) W ∧ M.bit (blockWireM M r g b) W)
  else
    (M.bit (blockWireM M r g c) W ↔ Xor (M.bit (blockWireM M r g a) W) (M.bit (blockWireM M r g b) W))

def BlockWitness (M:Model) (r m rp:M.Num) (s:SEnv M) (W:M.Str) : Prop :=
  VLayout M rp W ∧ ∀ g,M.le g (nv M 2)→∀ k,strict M k m→
    ∀ a b c,M.le a r→M.le b r→M.le c r→Triple M r k a b c (which s g)→BlockGate M r g k a b c s W

theorem block_gate_sem (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (r m g k a b c:M.Num) (h:BlockEmit M r m s q) (hg:M.le g (nv M 2)) (hk:strict M k m) (W:M.Str) :
    GateSem M (blockPosM M m g k) (blockWireM M r g a) (blockWireM M r g b) (blockWireM M r g c) q W ↔
      BlockGate M r g k a b c s W := by
  unfold GateSem BlockGate
  have ht:=block_tag_at M HV s q r m g k h hg hk
  by_cases hb:M.bit k (which s g 3)
  · simp [hb,ht.mpr hb]
  · have hb':¬M.bit (blockPosM M m g k) (q 3):=fun h=>hb (ht.mp h)
    simp [hb,hb']

theorem block_witness_iff (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (r m rp:M.Num) (hD:suc M rp=blockAreaM M r) (h:BlockEmit M r m s q) (W:M.Str) :
    GateWitness M rp (blockCountM M m) q W ↔ BlockWitness M r m rp s W := by
  let F:=basic_facts M HV s
  have bw (g v:M.Num) (hg:M.le g (nv M 2)) (hv:M.le v r) : M.le (blockWireM M r g v) rp := by
    have hh:=block_wire_bound M HV s r g v hg hv; rw [←hD] at hh; exact (F.B11 _ _).mpr hh
  constructor
  · rintro ⟨hl,hv⟩
    refine ⟨hl,?_⟩
    intro g hg k hk a b c ha hb hc htr
    exact (block_gate_sem M HV s q r m g k a b c h hg hk W).mp
      (hv _ (block_row_bound M HV s m g k hg hk) _ _ _ (bw g a hg ha) (bw g b hg hb) (bw g c hg hc)
        ⟨(block_table_at M HV s q r m rp g k a 0 hD h hg hk ha (by decide)).mpr htr.1,
         (block_table_at M HV s q r m rp g k b 1 hD h hg hk hb (by decide)).mpr htr.2.1,
         (block_table_at M HV s q r m rp g k c 2 hD h hg hk hc (by decide)).mpr htr.2.2⟩)
  · rintro ⟨hl,hv⟩
    refine ⟨hl,?_⟩
    intro K hK A B C hA hB hC htr
    obtain ⟨g,hg,k,hk,rfl⟩:=block_row_coverage M HV s m K hK
    obtain ⟨a,ha,rfl,ha'⟩:=(block_table_exact M HV s q r m rp g k A 0 hD h hg hk hA (by decide)).mp htr.1
    obtain ⟨b,hb,rfl,hb'⟩:=(block_table_exact M HV s q r m rp g k B 1 hD h hg hk hB (by decide)).mp htr.2.1
    obtain ⟨c,hc,rfl,hc'⟩:=(block_table_exact M HV s q r m rp g k C 2 hD h hg hk hC (by decide)).mp htr.2.2
    exact (block_gate_sem M HV s q r m g k a b c h hg hk W).mpr (hv g hg k hk a b c ha hb hc ⟨ha',hb',hc'⟩)
end
end ATG.PaperIVBalanced1084
