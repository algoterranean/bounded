import PaidTransport3486

namespace G3486
open G3446 ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.PaperII.BinarySharpSAT1071
open PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.PrefixVerifier PaperI.PrefixInternal
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {P:Structure}{H:SmallFacts P}

theorem marked_exists_v0 (M:Model)(HV:Satisfies M V0.Axiom)(X:M.Str):∃F:M.Str,MarkedI M F:=by
  let s:SEnv M:=fun _=>X
  let F:=basic_facts M HV s
  let r:=suc M M.zero
  have hpos:strict M M.zero r:=(F.B11 _ _).mp (le_refl F _)
  obtain ⟨Y,hy,hbits⟩:=trace_projection_v0 M HV X r hpos M.zero rfl
  exact ⟨Y,M.zero,hy,(hbits _ hpos).mpr (Or.inl rfl)⟩

include H in
theorem full_degree_paid (O:PaidOrder (Big P))(marked:∃F:P.Carrier,MarkedI (Big P) F)
    (E d:P.Carrier)
    (h:∀F:P.Carrier,MarkedI (Big P) F→
      (ClockedTerminalI (Big P) true E F d∧OrdinarySatI (Big P) F)∨
      (ClockedTerminalI (Big P) false E F d∧¬OrdinarySatI (Big P) F)):
    small P d:=by
  obtain ⟨F,hF⟩:=marked
  rcases h F hF with ⟨hr,_⟩|⟨hr,_⟩
  · exact degree_paid_by_actual_clock (H:=H) O true E F d hr
  · exact degree_paid_by_actual_clock (H:=H) O false E F d hr

theorem full_tdec_equiv (O:PaidOrder (Big P))(marked:∃F:P.Carrier,MarkedI (Big P) F):
    OrdinaryTDecI (Big P)↔OrdinaryTDecI (SmallModel P H):=by
  constructor
  · rintro ⟨E,d,hd,hG,h⟩
    have hpaid:=full_degree_paid (H:=H) O marked E d h
    let d' : (SmallModel P H).Num:=⟨d,hpaid⟩
    refine ⟨E,d',hd,(valid_code_absolute (H:=H) O E).mp hG,?_⟩
    intro F hF
    rcases h F ((big_marked_iff (H:=H) O F).mpr hF) with ⟨ht,hS⟩|⟨ht,hS⟩
    · exact Or.inl ⟨(clocked_terminal_absolute O E F d' true).mp ht,(ordinary_sat_absolute (H:=H) F).mp hS⟩
    · exact Or.inr ⟨(clocked_terminal_absolute O E F d' false).mp ht,fun hh=>hS ((ordinary_sat_absolute (H:=H) F).mpr hh)⟩
  · rintro ⟨E,d,hd,hG,h⟩
    refine ⟨E,d.val,hd,(valid_code_absolute (H:=H) O E).mpr hG,?_⟩
    intro F hF
    rcases h F ((big_marked_iff (H:=H) O F).mp hF) with ⟨ht,hS⟩|⟨ht,hS⟩
    · exact Or.inl ⟨(clocked_terminal_absolute O E F d true).mpr ht,(ordinary_sat_absolute (H:=H) F).mpr hS⟩
    · exact Or.inr ⟨(clocked_terminal_absolute O E F d false).mpr ht,fun hh=>hS ((ordinary_sat_absolute (H:=H) F).mp hh)⟩

-- Literal markedFormula semantics needs only elementary order, not
-- the false claim that the full-magnitude model satisfies V0 comprehension.
theorem marked_full_sem (M:Model)(O:PaidOrder M)(n:NEnv M)(s:SEnv M):
    Eval M n s markedFormula↔MarkedI M (s 0):=by
  change (∃i,M.le i (M.length (s 0))∧M.length (s 0)=sc M i∧M.bit i (s 0))↔_
  constructor
  · rintro ⟨i,_,hi,hb⟩;exact ⟨i,hi,hb⟩
  · rintro ⟨i,hi,hb⟩
    exact ⟨i,hi.symm ▸ O.order.addL _ _,hi,hb⟩

theorem full_formula_sem (M:Model)(O:PaidOrder M)(n:NEnv M)(s:SEnv M):
    FullFormula.Holds M n s OrdinaryTDecFormula↔OrdinaryTDecI M:=by
  unfold OrdinaryTDecFormula OrdinaryTDecI
  simp only [FullFormula.Holds,validDecCodeFull_semI,marked_full_sem M O,clockedTerminalFull_semI,
    ordinaryRawSatFull_sem,ATG.TwoSorted.push,Eval,ATG.TwoSorted.evalTerm]

-- For every canonical bridge model (the usual S₂¹ interpretation),
-- the actual historical closed binary sentence agrees with the literal
-- *all-magnitude* translation of the SAME ordinary signed full records.
theorem full_magnitude_closed_equiv (O:PaidOrder (Big P))
    (HV:Satisfies (SmallModel P H) V0.Axiom)
    (n:NEnv (Big P))(s:SEnv (Big P)):
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec ↔
      FullFormula.Holds (Big P) n s OrdinaryTDecFormula := by
  have hm:∃F:P.Carrier,MarkedI (Big P) F:=by
    obtain ⟨F,hF⟩:=marked_exists_v0 (SmallModel P H) HV (smallZero P)
    exact ⟨F,(big_marked_iff (H:=H) O F).mpr hF⟩
  unfold BinaryTDec
  exact (literal_closed_exact P H _).trans
    ((OrdinaryTDecFormula_sem _ HV _ _).trans
      ((full_tdec_equiv (H:=H) O hm).symm.trans (full_formula_sem _ O n s).symm))

#print axioms marked_exists_v0
#print axioms full_degree_paid
#print axioms full_tdec_equiv
#print axioms marked_full_sem
#print axioms full_formula_sem
#print axioms full_magnitude_closed_equiv
end
end G3486
