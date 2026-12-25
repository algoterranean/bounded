import PaperIVBalancedBlockPack1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000

/-- Actual reconstruction from three legal valuations with already
matched current and next input coordinates. The new spare wire is a
zero-valued source coordinate, not an assumed zero in the combined model. -/
theorem pack_linked_blocks (M:Model)(HV:Satisfies M V0.Axiom)(s:SEnv M)
    (r m rp e z:M.Num)(he:M.le e r)(hz:M.le z r)
    (hD:suc M rp=blockAreaM M r)
    (A B C:M.Str)
    (hA:GateWitness M r m (which s M.zero) A)
    (hB:GateWitness M r m (which s M.one) B)
    (hC:GateWitness M r m (which s (nv M 2)) C)
    (hcur:∀ i,M.le i e→(M.bit i A ↔ M.bit i B))
    (hnext:∀ i,M.le i e→∀ v,M.le v r→tableM M r i v ((withNext s s) 4)→(M.bit v A ↔ M.bit i C))
    (hzero:¬M.bit z A):
    ∃ W,BlockWitness M r m rp s W ∧ Linked M r e (withNext s s) W ∧
      ¬M.bit (blockWireM M r M.zero z) W ∧
      (∀ i,M.le i r→(M.bit (blockWireM M r M.zero i) W ↔ M.bit i A)) ∧
      (∀ i,M.le i r→(M.bit (blockWireM M r M.one i) W ↔ M.bit i B)) ∧
      (∀ i,M.le i r→(M.bit (blockWireM M r (nv M 2) i) W ↔ M.bit i C)) :=by
  let F:=basic_facts M HV s
  let vals:=valuationEnv A B C
  have h01:=slot_zero_ne_one M HV s
  have h20:=slot_two_ne_zero M HV s
  have h21:=slot_two_ne_one M HV s
  have hOne:nv M 1=M.one:=zero_add F HV s _
  have hw (g:M.Num)(hg:M.le g (nv M 2)):GateWitness M r m (which s g) (whichVal vals g):=by
    obtain ⟨i,hi,he⟩:=numeral_exhaust F g 2 hg
    have hh:i=0∨i=1∨i=2:=by omega
    rcases hh with rfl|rfl|rfl
    · change g=M.zero at he
      subst g
      simpa [whichVal,vals,valuationEnv] using hA
    · rw [hOne] at he
      subst g
      simpa [whichVal,vals,valuationEnv,Ne.symm h01] using hB
    · subst g
      simpa [whichVal,vals,valuationEnv,h20,h21] using hC
  obtain ⟨W,hW,hbits⟩:=pack_block_gate_witness M HV r m rp s vals hD hw
  have ha (i:M.Num)(hi:M.le i r):M.bit (blockWireM M r M.zero i) W ↔ M.bit i A:=by
    simpa [whichVal,vals,valuationEnv] using hbits M.zero (F.B9 _) i hi
  have hb (i:M.Num)(hi:M.le i r):M.bit (blockWireM M r M.one i) W ↔ M.bit i B:=by
    simpa [whichVal,vals,valuationEnv,Ne.symm h01] using hbits M.one (slot_one_le_two M HV s) i hi
  have hc (i:M.Num)(hi:M.le i r):M.bit (blockWireM M r (nv M 2) i) W ↔ M.bit i C:=by
    simpa [whichVal,vals,valuationEnv,h20,h21] using hbits (nv M 2) (le_refl F _) i hi
  refine ⟨W,hW,⟨?_,?_⟩,fun h=>hzero ((ha _ hz).mp h),ha,hb,hc⟩
  · intro i hi
    have h':=le_trans F HV s _ _ _ hi he
    exact (ha i h').trans ((hcur i hi).trans (hb i h').symm)
  · intro i hi v hv hs
    have h':=le_trans F HV s _ _ _ hi he
    exact (ha v hv).trans ((hnext i hi v hv hs).trans (hc i h').symm)

#print axioms pack_linked_blocks
end ATG.PaperIVBalanced1085
