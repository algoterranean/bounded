import Append3331
namespace PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixTokens
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

def AllHit3331(R:M.Num→M.Num→Prop)(a:M.Num→Prop):Prop:=
  ∀b k,ClauseGrammarI M k (RawWindowCode M R b k)→RawHitI M (RawWindowCode M R b k) a

def Name3331(R:M.Num→M.Num→Prop)(n:M.Num):Prop:=
  ∃b k i p,ClauseGrammarI M k (RawWindowCode M R b k)∧RawLiteralI M (RawWindowCode M R b k) i n p

omit F H s in
theorem literal_congr3331(Q V:M.Num→M.Num→Prop)(he:∀i c,Q i c↔V i c)
    (i n p:M.Num):RawLiteralI M Q i n p↔RawLiteralI M V i n p:=
  ⟨rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mp h),
   rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mpr h)⟩

omit F H s in
theorem hit_congr3331(Q V:M.Num→M.Num→Prop)(he:∀i c,Q i c↔V i c)(a:M.Num→Prop):
    RawHitI M Q a↔RawHitI M V a:=by
  constructor <;> rintro ⟨i,n,p,hl,hh⟩ <;> refine ⟨i,n,p,?_,hh⟩
  · exact (literal_congr3331 Q V he i n p).mp hl
  · exact (literal_congr3331 Q V he i n p).mpr hl

theorem clause_bound3331(R:M.Num→M.Num→Prop)(N b k:M.Num)
    (hr:BlockOK M M.zero N R)(hc:ClauseGrammarI M k (RawWindowCode M R b k)):
    M.le (M.add b k) N:=by
  obtain ⟨e,he,_,hclose⟩:=clause_window_close_global3331 F H s R b k hc
  have h:strict M (M.add b e) N:=by simpa [zero_add F H s] using (hr.1 _ _ hclose).2
  rw [←he,←show suc M (M.add b e)=M.add b (suc M e) from (F.B4 b e).symm]
  exact suc_le_of_strict F _ _ h

-- Transport actual literal occurrence and hit predicates, across a single
-- appended unit. All valid clause windows are included, not just emitted owners.
theorem names_append3331(R:M.Num→M.Num→Prop)(N n pol m:M.Num)
    (hr:GlobalRawGrammar M R N)(hp:pol=M.zero∨pol=M.one):
    Name3331 (appendStream3331 R (SignedUnit3331 M n pol) N) m↔
      Name3331 R m∨m=n:=by
  let U:=SignedUnit3331 M n pol
  let L:=M.add n (nv M 5)
  have hu:=signedUnitGrammar3331 F H s n pol hp
  have hpos:strict M M.zero L:=by
    obtain ⟨_,_,ho,_,_⟩:=hu.2
    simpa [zero_add F H s] using (hu.1.1 _ _ ho).2
  constructor
  · rintro ⟨b,k,i,p,hc,hl⟩
    rcases append_owners3331 F H s R U N L b k hr hu hpos hc with ⟨hbound,hcold⟩|⟨hbn,hkl⟩
    · exact Or.inl ⟨b,k,i,p,hcold,(literal_congr3331 _ _ (old_window3331 F H s R U N b k hbound) _ _ _).mp hl⟩
    · subst b; subst k
      have h:RawLiteralI M U i m p:=
        (literal_congr3331 _ _ (new_window3331 F H s R U N L hr.1 hu.1) _ _ _).mp hl
      exact Or.inr (signedUnitLiteral3331 F H s _ _ hp _ _ _ h).2.1
  · rintro (⟨b,k,i,p,hc,hl⟩|hm)
    · have hbound:=clause_bound3331 F H s R N b k hr.1 hc
      have he:=old_window3331 F H s R U N b k hbound
      exact ⟨b,k,i,p,clause_grammar_congrI F H s k _ _ (fun j c=>(he j c).symm) hc,
        (literal_congr3331 _ _ he _ _ _).mpr hl⟩
    · subst m
      have he:=new_window3331 F H s R U N L hr.1 hu.1
      have hl:RawLiteralI M U M.one n pol:=by
        apply rawLiteral_from_litAt F _ _ _ _ hp
        intro off c h;exact Or.inr (Or.inl ⟨off,rfl,h⟩)
      exact ⟨N,L,M.one,pol,clause_grammar_congrI F H s L _ _ (fun j c=>(he j c).symm) hu,
        (literal_congr3331 _ _ he _ _ _).mpr hl⟩

theorem hits_append3331(R:M.Num→M.Num→Prop)(N n pol:M.Num)
    (a:M.Num→Prop)(hr:GlobalRawGrammar M R N)(hp:pol=M.zero∨pol=M.one):
    AllHit3331 (appendStream3331 R (SignedUnit3331 M n pol) N) a↔
      AllHit3331 R a∧(a n↔pol=M.one):=by
  let U:=SignedUnit3331 M n pol
  let L:=M.add n (nv M 5)
  have hu:=signedUnitGrammar3331 F H s n pol hp
  have hpos:strict M M.zero L:=by
    obtain ⟨_,_,ho,_,_⟩:=hu.2
    simpa [zero_add F H s] using (hu.1.1 _ _ ho).2
  have hn:=new_window3331 F H s R U N L hr.1 hu.1
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro b k hc
      have he:=old_window3331 F H s R U N b k (clause_bound3331 F H s R N b k hr.1 hc)
      exact (hit_congr3331 _ _ he a).mp (h b k (clause_grammar_congrI F H s k _ _ (fun i c=>(he i c).symm) hc))
    · exact (signedUnitHit3331 F H s n pol hp a).mp
        ((hit_congr3331 _ _ hn a).mp (h N L (clause_grammar_congrI F H s L _ _ (fun i c=>(hn i c).symm) hu)))
  · rintro ⟨ha,hb⟩ b k hc
    rcases append_owners3331 F H s R U N L b k hr hu hpos hc with ⟨hbound,hcold⟩|⟨hbn,hkl⟩
    · exact (hit_congr3331 _ _ (old_window3331 F H s R U N b k hbound) a).mpr (ha b k hcold)
    · subst b; subst k
      exact (hit_congr3331 _ _ hn a).mpr ((signedUnitHit3331 F H s n pol hp a).mpr hb)

def MaxName3331(R:M.Num→M.Num→Prop)(cap:M.Num):Prop:=
  (∀n,Name3331 R n→M.le n cap)∧Name3331 R cap

theorem maxName_append3331(R:M.Num→M.Num→Prop)(N n pol cap:M.Num)
    (hr:GlobalRawGrammar M R N)(hp:pol=M.zero∨pol=M.one)
    (hc:MaxName3331 R cap)(hn:M.le n cap):
    MaxName3331 (appendStream3331 R (SignedUnit3331 M n pol) N) cap:=by
  refine ⟨?_,(names_append3331 F H s R N n pol cap hr hp).mpr (Or.inl hc.2)⟩
  intro m hm
  rcases (names_append3331 F H s R N n pol m hr hp).mp hm with h|rfl
  · exact hc.1 m h
  · exact hn

theorem maxName_unique3331(R:M.Num→M.Num→Prop)(c d:M.Num)
    (hc:MaxName3331 R c)(hd:MaxName3331 R d):c=d:=
  F.B7 _ _ (hd.1 c hc.2) (hc.1 d hd.2)

#print axioms literal_congr3331
#print axioms hit_congr3331
#print axioms clause_bound3331
#print axioms names_append3331
#print axioms hits_append3331
#print axioms maxName_append3331
#print axioms maxName_unique3331
end PaperI.PrefixReverse.Z3331
