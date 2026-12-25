import PaperIIActualOldLanguageBarrier1068

/-! The natural embedding of old arithmetic formulas cannot produce the
expanded SAT certificate sentence verbatim: the additional formed code
names must actually be eliminated. -/
set_option maxHeartbeats 600000
namespace ATG.PaperII.ActualOldLanguageReduct1068
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVCodedSubstitution
open ATG.PaperII.LiteralNativeSentence ATG.PaperII.FormedVerifierName
noncomputable section

theorem sub_old {k n:Nat}{ctx:Fin k→Ty}{dst:Fin n→Ty}(sub:CSubs ctx dst)
    (hs:∀ j,oldTerm (sub j)):{s:Ty}→(a:CTerm k ctx s) → oldTerm a →
    oldTerm (ctsubst sub a)
  | _,.var j,_=>by simpa only [ctsubst] using hs j
  | _,.app f ts,ha=>by
    change primitive f ∧ (∀ j,oldTerm (ctsubst sub (ts j)))
    exact ⟨ha.1,fun j=>sub_old sub hs (ts j) (ha.2 j)⟩

theorem wk_old {k:Nat}{ctx:Fin k→Ty}{s:Ty}(t:Ty)(a:CTerm k ctx s)(ha:oldTerm a):
    oldTerm (wk t a):=sub_old (cweakSub t) (fun j=>by simp [cweakSub,oldTerm]) a ha

theorem liftN_old {k:Nat}{ctx:Fin k→Ty}(n:NT ctx)(hn:∀ i,oldTerm (n i)):
    ∀ i,oldTerm (liftN n i):=by
  intro i;cases i with
  | zero=>exact True.intro
  | succ j=>exact wk_old _ _ (hn j)

theorem liftS_old {k:Nat}{ctx:Fin k→Ty}(s:ST ctx)(hs:∀ i,oldTerm (s i)):
    ∀ i,oldTerm (liftS s i):=by
  intro i;cases i with
  | zero=>exact True.intro
  | succ j=>exact wk_old _ _ (hs j)

theorem numTerm_old {k:Nat}{ctx:Fin k→Ty}(n:NT ctx)(s:ST ctx)
    (hn:∀ i,oldTerm (n i))(hs:∀ i,oldTerm (s i))(t:ATG.TwoSorted.NTerm):
    oldTerm (numTerm n s t):=by
  induction t with
  | var i=>exact hn i
  | zero=>exact ⟨True.intro,fun j=>Fin.elim0 j⟩
  | one=>exact ⟨True.intro,fun j=>Fin.elim0 j⟩
  | add a b ha hb=>
    refine ⟨True.intro,?_⟩
    intro j;fin_cases j
    · exact ha
    · exact hb
  | mul a b ha hb=>
    refine ⟨True.intro,?_⟩
    intro j;fin_cases j
    · exact ha
    · exact hb
  | length i=>exact ⟨True.intro,fun _=>hs i⟩

theorem bounded_old (p:ATG.TwoSorted.Formula):
    ∀ {k:Nat}{ctx:Fin k→Ty}(n:NT ctx)(s:ST ctx)
      (hn:∀ i,oldTerm (n i))(hs:∀ i,oldTerm (s i)),oldFormula (bounded n s p):=by
  induction p with
  | falsum | truth=>intros;exact True.intro
  | eq a b | le a b=>intros;exact ⟨numTerm_old _ _ ‹_› ‹_› _,numTerm_old _ _ ‹_› ‹_› _⟩
  | strEq i j=>intro k ctx n s hn hs;exact ⟨hs i,hs j⟩
  | bit a j=>intro k ctx n s hn hs;exact ⟨numTerm_old _ _ hn hs a,hs j⟩
  | not p hp=>intros;exact hp _ _ ‹_› ‹_›
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intro k ctx n s hn hs;exact ⟨hp n s hn hs,hq n s hn hs⟩
  | allLE t p hp | someLE t p hp=>
    intro k ctx n s hn hs
    exact ⟨⟨True.intro,wk_old _ _ (numTerm_old n s hn hs t)⟩,
      hp _ _ (liftN_old n hn) (fun j=>wk_old _ _ (hs j))⟩

theorem full_old (p:ATG.TwoSorted.FullFormula):
    ∀ {k:Nat}{ctx:Fin k→Ty}(n:NT ctx)(s:ST ctx)
      (hn:∀ i,oldTerm (n i))(hs:∀ i,oldTerm (s i)),oldFormula (full n s p):=by
  induction p with
  | bounded p=>intros;exact bounded_old p _ _ ‹_› ‹_›
  | falsum | truth=>intros;exact True.intro
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intro k ctx n s hn hs;exact ⟨hp n s hn hs,hq n s hn hs⟩
  | not p hp=>intros;exact hp _ _ ‹_› ‹_›
  | allN p hp | someN p hp=>intro k ctx n s hn hs;exact hp _ _ (liftN_old n hn) (fun j=>wk_old _ _ (hs j))
  | allS p hp | someS p hp=>intro k ctx n s hn hs;exact hp _ _ (fun j=>wk_old _ _ (hn j)) (liftS_old s hs)

theorem literalTotal_not_image (p:ATG.TwoSorted.FullFormula)(n:NT C0)(s:ST C0)
    (hn:∀ i,oldTerm (n i))(hs:∀ i,oldTerm (s i)):
    full n s p≠literalTotal nativeNames:=by
  intro he;exact literalTotal_not_old (he ▸ full_old p n s hn hs)

#print axioms sub_old
#print axioms wk_old
#print axioms numTerm_old
#print axioms bounded_old
#print axioms full_old
#print axioms literalTotal_not_image
end
end ATG.PaperII.ActualOldLanguageReduct1068
