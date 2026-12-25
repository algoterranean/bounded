import PaperIVBalancedPad1085
namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000

theorem pad_old_triple (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L k a b c:M.Num)(he:PadEmit M r m R L s q)
    (hk:strict M k L)(ho:strict M k m)(ha:M.le a R)(hb:M.le b R)(hc:M.le c R):
    Triple M R k a b c q ↔
      M.le a r ∧ M.le b r ∧ M.le c r ∧ Triple M r k a b c s :=by
  unfold Triple
  rw [pad_old_cell M HV s q r m R L k a 0 he hk ho ha (by decide),
      pad_old_cell M HV s q r m R L k b 1 he hk ho hb (by decide),
      pad_old_cell M HV s q r m R L k c 2 he hk ho hc (by decide)]
  tauto

theorem pad_new_triple (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L k a b c:M.Num)(he:PadEmit M r m R L s q)
    (hk:strict M k L)(hn:M.le m k)(ha:M.le a R)(hb:M.le b R)(hc:M.le c R):
    Triple M R k a b c q ↔ a=M.zero ∧ b=M.zero ∧ c=M.zero :=by
  unfold Triple
  rw [pad_new_cell M HV s q r m R L k a 0 he hk hn ha (by decide),
      pad_new_cell M HV s q r m R L k b 1 he hk hn hb (by decide),
      pad_new_cell M HV s q r m R L k c 2 he hk hn hc (by decide)]

theorem pad_WF (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L:M.Num)(he:PadEmit M r m R L s q)
    (hr:M.le r R)(hWF:GateWF M r m s):
    GateWF M R L q :=by
  let F:=basic_facts M HV s
  intro k hk
  by_cases ho:strict M k m
  · obtain ⟨a,b,c,ha,hb,hc,ht,hu⟩:=hWF k ho
    have ha':=le_trans F HV s _ _ _ ha hr
    have hb':=le_trans F HV s _ _ _ hb hr
    have hc':=le_trans F HV s _ _ _ hc hr
    refine ⟨a,b,c,ha',hb',hc',(pad_old_triple M HV s q r m R L k a b c he hk ho ha' hb' hc').mpr ⟨ha,hb,hc,ht⟩,?_⟩
    intro A B C hA hB hC ht'
    obtain ⟨h1,h2,h3,h4⟩:=(pad_old_triple M HV s q r m R L k A B C he hk ho hA hB hC).mp ht'
    exact hu A B C h1 h2 h3 h4
  · have hn:M.le m k:=by
      rcases F.B10 k m with hl|hl
      · by_cases he:k=m
        · rw [he]; exact le_refl F _
        · exact False.elim (ho ⟨hl,he⟩)
      · exact hl
    have hz:=F.B9 R
    refine ⟨M.zero,M.zero,M.zero,hz,hz,hz,(pad_new_triple M HV s q r m R L k M.zero M.zero M.zero he hk hn hz hz hz).mpr ⟨rfl,rfl,rfl⟩,?_⟩
    intro A B C hA hB hC ht'
    exact (pad_new_triple M HV s q r m R L k A B C he hk hn hA hB hC).mp ht'

theorem pad_uniform_compiler (M:Model)(HV:Satisfies M V0.Axiom)(s:SEnv M)
    (r m R L:M.Num)(hr:M.le r R)(hWF:GateWF M r m s):
    ∃ q,PadEmit M r m R L s q ∧ GateWF M R L q :=by
  obtain ⟨q,he⟩:=pad_tables_exist M HV r m R L s
  exact ⟨q,he,pad_WF M HV s q r m R L he hr hWF⟩

#print axioms pad_WF
#print axioms pad_uniform_compiler
end ATG.PaperIVBalanced1085
