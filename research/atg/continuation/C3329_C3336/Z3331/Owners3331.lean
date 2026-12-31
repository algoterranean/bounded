import SignedUnit3331
namespace PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixTokens
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem clause_window_positive3331 (R:M.Num→M.Num→Prop)(b L:M.Num)
    (hg:ClauseGrammarI M L (RawWindowCode M R b L)):strict M M.zero L:=by
  obtain ⟨_,_,_,ho,_,_⟩:=hg
  exact ho.1

theorem clause_window_open_global3331 (R:M.Num→M.Num→Prop)(b L:M.Num)
    (hg:ClauseGrammarI M L (RawWindowCode M R b L)):R b M.zero:=by
  obtain ⟨_,_,_,ho,_,_⟩:=hg
  simpa [F.B3] using ho.2

theorem clause_window_close_global3331 (R:M.Num→M.Num→Prop)(b L:M.Num)
    (hg:ClauseGrammarI M L (RawWindowCode M R b L)):
    ∃e,suc M e=L∧strict M e L∧R (M.add b e) M.one:=by
  obtain ⟨_,e,he,_,hc,_⟩:=hg
  exact ⟨e,he,hc.1,hc.2⟩

theorem clause_window_inside_open3331 (R:M.Num→M.Num→Prop)(b L j:M.Num)
    (hg:ClauseGrammarI M L (RawWindowCode M R b L))
    (hlo:M.le b j)(hhi:strict M j (M.add b L))(ho:R j M.zero):j=b:=by
  obtain ⟨off,he⟩:=(le_difference F H s b j).mp hlo
  have hb:strict M off L:=strict_cancel_add_left F H s _ _ _ (he.symm ▸ hhi)
  have h : RawWindowCode M R b L off M.zero:=⟨hb,he.symm ▸ ho⟩
  have h0:=clause_open3331 F H s _ _ _ hg h
  rw [h0,F.B3] at he
  exact he.symm

theorem clause_same_start3331 (R:M.Num→M.Num→Prop)(b L K:M.Num)
    (hg:ClauseGrammarI M L (RawWindowCode M R b L))
    (hh:ClauseGrammarI M K (RawWindowCode M R b K)):L=K:=by
  obtain ⟨e,he,heL,hc⟩:=clause_window_close_global3331 F H s R b L hg
  obtain ⟨f,hf,hfK,hd⟩:=clause_window_close_global3331 F H s R b K hh
  rcases F.B10 L K with h|h
  · have h' : RawWindowCode M R b K e M.one:=⟨strict_le_trans F H s _ _ _ heL h,hc⟩
    exact he.symm.trans (clause_close3331 F H s _ _ _ hh h')
  · have h' : RawWindowCode M R b L f M.one:=⟨strict_le_trans F H s _ _ _ hfK h,hd⟩
    exact (hf.symm.trans (clause_close3331 F H s _ _ _ hg h')).symm

-- Any valid clauses covering the same global token have the same start
-- and length. No parser-owner uniqueness is assumed.
theorem clause_owner_unique3331 (R:M.Num→M.Num→Prop)(b L d K j:M.Num)
    (hg:ClauseGrammarI M L (RawWindowCode M R b L))
    (hh:ClauseGrammarI M K (RawWindowCode M R d K))
    (h1:M.le b j)(h2:strict M j (M.add b L))
    (h3:M.le d j)(h4:strict M j (M.add d K)):b=d∧L=K:=by
  have hbd:b=d:=by
    rcases F.B10 b d with h|h
    · have hd:=clause_window_open_global3331 F H s R d K hh
      exact (clause_window_inside_open3331 F H s R b L d hg h
        (le_strict_trans F H s _ _ _ h3 h2) hd).symm
    · have hb:=clause_window_open_global3331 F H s R b L hg
      exact clause_window_inside_open3331 F H s R d K b hh h
        (le_strict_trans F H s _ _ _ h1 h4) hb
  subst d
  exact ⟨rfl,clause_same_start3331 F H s R b L K hg hh⟩

#print axioms clause_window_positive3331
#print axioms clause_window_open_global3331
#print axioms clause_window_close_global3331
#print axioms clause_window_inside_open3331
#print axioms clause_same_start3331
#print axioms clause_owner_unique3331
end PaperI.PrefixReverse.Z3331
