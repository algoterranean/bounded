import RawVal3331
namespace PaperI.PrefixReverse.Z3347
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixTokens
open PaperI.PrefixInternal PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

-- A real old-language clause x_0 ∨ ¬x_0, not a replacement carrier.
def TautLocal3347(M:Model)(j c:M.Num):Prop:=
  (j=M.zero∧c=M.zero)∨
  (∃off,j=M.add M.one off∧MLitAt M M.zero M.one off c)∨
  (∃off,j=M.add (nv M 4) off∧MLitAt M M.zero M.zero off c)∨
  (j=nv M 7∧c=M.one)

theorem taut_pos_lit3347 : RawLiteralI M (TautLocal3347 M) M.one M.zero M.one:=by
  apply rawLiteral_from_litAt F _ _ _ _ (Or.inr rfl)
  intro off c h;exact Or.inr (Or.inl ⟨off,rfl,h⟩)

theorem taut_neg_lit3347 : RawLiteralI M (TautLocal3347 M) (nv M 4) M.zero M.zero:=by
  apply rawLiteral_from_litAt F _ _ _ _ (Or.inl rfl)
  intro off c h;exact Or.inr (Or.inr (Or.inl ⟨off,rfl,h⟩))

theorem taut_grammar3347 : ClauseGrammarI M (nv M 8) (TautLocal3347 M):=by
  let Q:=TautLocal3347 M
  have h1:=singleBlockOK M F M.zero M.zero
  have h2:=litBlockOK F H s M.one M.zero M.one (Or.inr rfl)
  have h12:=block_appendI F H s M.zero M.one (litLenI M M.zero) _ _ h1
    (by simpa [zero_add F H s] using h2)
  have he:litLenI M M.zero=nv M 3:=by simp [litLenI,zero_add F H s]
  rw [he,←nv_one F H s,nv_add F] at h12
  -- h12's first literal base now written nv1; switch back after combining.
  have h3:=litBlockOK F H s (nv M 4) M.zero M.zero (Or.inl rfl)
  rw [he] at h3
  have h123:=block_appendI F H s M.zero (nv M 4) (nv M 3) _ _ h12
    (by simpa [zero_add F H s] using h3)
  rw [nv_add F] at h123
  have h4:=singleBlockOK M F (nv M 7) M.one
  have h1234:=block_appendI F H s M.zero (nv M 7) M.one _ _ h123
    (by simpa [zero_add F H s] using h4)
  rw [←nv_one F H s,nv_add F] at h1234
  have hQ:BlockOK M M.zero (nv M 8) Q:=by
    exact ⟨fun j c h=>h1234.1 _ _ (by simpa only [Q,TautLocal3347,or_assoc,nv_one F H s] using h),
      fun j hlo hhi=>by obtain ⟨c,hc⟩:=h1234.2.1 _ hlo hhi;exact ⟨c,by simpa only [Q,TautLocal3347,or_assoc,nv_one F H s] using hc⟩,
      fun j c d h h'=>h1234.2.2 _ _ _ (by simpa only [Q,TautLocal3347,or_assoc,nv_one F H s] using h) (by simpa only [Q,TautLocal3347,or_assoc,nv_one F H s] using h')⟩
  have hend:suc M (nv M 7)=nv M 8:=by rw [suc,←nv_one F H s,nv_add F]
  have hopen:Q M.zero M.zero:=Or.inl ⟨rfl,rfl⟩
  have hclose:Q (nv M 7) M.one:=Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))
  have hl:=taut_pos_lit3347 F H s
  have hr:=taut_neg_lit3347 F H s
  obtain ⟨hlo,hhi⟩:=lit_inside_clauseI F H s Q _ _ _ _ _ hQ hend hopen hclose hl
  obtain ⟨hlo',hhi'⟩:=lit_inside_clauseI F H s Q _ _ _ _ _ hQ hend hopen hclose hr
  refine ⟨hQ,nv M 7,hend,hopen,hclose,?_⟩
  intro j c h
  rcases h with h|⟨off,hj,h⟩|⟨off,hj,h⟩|h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨M.one,M.zero,M.one,hl,hlo,hj ▸ F.B8 _ _,hj ▸ add_le_add_left F H s _ _ _ (litAt_spanI F H s _ _ _ _ h),hhi⟩)
  · exact Or.inr (Or.inr ⟨nv M 4,M.zero,M.zero,hr,hlo',hj ▸ F.B8 _ _,hj ▸ add_le_add_left F H s _ _ _ (litAt_spanI F H s _ _ _ _ h),hhi'⟩)
  · exact Or.inr (Or.inl h)

theorem taut_hit3347 (a:M.Num→Prop):RawHitI M (TautLocal3347 M) a:=by
  by_cases h:a M.zero
  · exact ⟨M.one,M.zero,M.one,taut_pos_lit3347 F H s,⟨fun _=>rfl,fun _=>h⟩⟩
  · exact ⟨nv M 4,M.zero,M.zero,taut_neg_lit3347 F H s,
      ⟨fun ha=>False.elim (h ha),fun he=>False.elim (one_ne_zero F H s he.symm)⟩⟩

theorem taut_code_bound3347(j c:M.Num)(h:TautLocal3347 M j c):M.le c (nv M 5):=by
  rcases h with ⟨_,rfl⟩|⟨off,_,h⟩|⟨off,_,h⟩|⟨_,rfl⟩
  · exact F.B9 _
  · rcases h with ⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> exact nv_le F _ _ (by decide)
  · rcases h with ⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> exact nv_le F _ _ (by decide)
  · rw [←nv_one F H s];exact nv_le F _ _ (by decide)

theorem taut_append_grammar3347(R:M.Num→M.Num→Prop)(N:M.Num)
    (hg:GlobalRawGrammar M R N):GlobalRawGrammar M (appendStream3331 R (TautLocal3347 M) N) (M.add N (nv M 8)):=by
  exact append_grammar3331 F H s R (TautLocal3347 M) N (nv M 8) hg
    (taut_grammar3347 F H s) (nv_strict F 0 8 (by decide))

theorem taut_append_hits3347(R:M.Num→M.Num→Prop)(N:M.Num)(a:M.Num→Prop)
    (hg:GlobalRawGrammar M R N):
    AllHit3331 (appendStream3331 R (TautLocal3347 M) N) a↔AllHit3331 R a:=by
  let U:=TautLocal3347 M
  let L:=nv M 8
  have hu:=taut_grammar3347 F H s
  have hp:strict M M.zero L:=nv_strict F 0 8 (by decide)
  have hn:=new_window3331 F H s R U N L hg.1 hu.1
  constructor
  · intro hh b k hc
    have he:=old_window3331 F H s R U N b k (clause_bound3331 F H s R N b k hg.1 hc)
    exact (hit_congr3331 _ _ he a).mp (hh b k (clause_grammar_congrI F H s k _ _ (fun i c=>(he i c).symm) hc))
  · intro hh b k hc
    rcases append_owners3331 F H s R U N L b k hg hu hp hc with ⟨hbound,hcold⟩|⟨hbn,hkl⟩
    · exact (hit_congr3331 _ _ (old_window3331 F H s R U N b k hbound) a).mpr (hh b k hcold)
    · subst b;subst k
      exact (hit_congr3331 _ _ hn a).mpr (taut_hit3347 F H s a)

#print axioms taut_pos_lit3347
#print axioms taut_neg_lit3347
#print axioms taut_grammar3347
#print axioms taut_hit3347
#print axioms taut_code_bound3347
#print axioms taut_append_grammar3347
#print axioms taut_append_hits3347
end PaperI.PrefixReverse.Z3347
