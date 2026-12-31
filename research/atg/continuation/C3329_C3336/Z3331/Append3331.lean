import Owners3331
namespace PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixTokens
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

def appendStream3331 (R U:M.Num→M.Num→Prop)(N j c:M.Num):Prop:=
  R j c∨∃k,j=M.add N k∧U k c

theorem shifted_block3331(U:M.Num→M.Num→Prop)(N L:M.Num)
    (hu:BlockOK M M.zero L U):
    BlockOK M N L (fun j c=>∃k,j=M.add N k∧U k c):=by
  refine ⟨?_,?_,?_⟩
  · rintro j c ⟨k,rfl,hk⟩
    have h:strict M k L:=by simpa [zero_add F H s] using (hu.1 _ _ hk).2
    exact ⟨F.B8 _ _,add_strict_left F H s _ _ _ h⟩
  · intro j hlo hhi
    obtain ⟨k,he⟩:=(le_difference F H s N j).mp hlo
    have hk:strict M k L:=strict_cancel_add_left F H s _ _ _ (he.symm ▸ hhi)
    obtain ⟨c,hc⟩:=hu.2.1 k (F.B9 _) (by simpa [zero_add F H s] using hk)
    exact ⟨c,k,he.symm,hc⟩
  · rintro j c d ⟨k,hk,hc⟩ ⟨l,hl,hd⟩
    have he:=add_cancel_left F H s _ _ _ (hk.symm.trans hl)
    subst l
    exact hu.2.2 _ _ _ hc hd

theorem append_block3331(R U:M.Num→M.Num→Prop)(N L:M.Num)
    (hr:BlockOK M M.zero N R)(hu:BlockOK M M.zero L U):
    BlockOK M M.zero (M.add N L) (appendStream3331 R U N):=by
  have h:=shifted_block3331 F H s U N L hu
  exact block_appendI F H s M.zero N L R _ hr (by simpa [zero_add F H s] using h)

theorem old_window3331(R U:M.Num→M.Num→Prop)(N b L:M.Num)
    (hb:M.le (M.add b L) N):
    ∀j c,RawWindowCode M (appendStream3331 R U N) b L j c↔RawWindowCode M R b L j c:=by
  intro j c
  constructor
  · rintro ⟨hj,hr|⟨k,he,hk⟩⟩
    · exact ⟨hj,hr⟩
    · have hlt:=strict_le_trans F H s _ _ _ (add_strict_left F H s _ _ _ hj) hb
      exact False.elim (hlt.2 (F.B7 _ _ hlt.1 (he.symm ▸ F.B8 N k)))
  · rintro ⟨hj,hc⟩
    exact ⟨hj,Or.inl hc⟩

theorem new_window3331(R U:M.Num→M.Num→Prop)(N L:M.Num)
    (hr:BlockOK M M.zero N R)(hu:BlockOK M M.zero L U):
    ∀j c,RawWindowCode M (appendStream3331 R U N) N L j c↔U j c:=by
  intro j c
  constructor
  · rintro ⟨hj,hc|⟨k,he,hk⟩⟩
    · have hlt:strict M (M.add N j) N:=by simpa [zero_add F H s] using (hr.1 _ _ hc).2
      exact False.elim (hlt.2 (F.B7 _ _ hlt.1 (F.B8 N j)))
    · have h:=add_cancel_left F H s _ _ _ he
      rw [h];exact hk
  · intro hj
    have hlt:strict M j L:=by simpa [zero_add F H s] using (hu.1 _ _ hj).2
    exact ⟨hlt,Or.inr ⟨j,rfl,hj⟩⟩

theorem append_grammar3331(R U:M.Num→M.Num→Prop)(N L:M.Num)
    (hr:GlobalRawGrammar M R N)(hu:ClauseGrammarI M L U)
    (hp:strict M M.zero L):
    GlobalRawGrammar M (appendStream3331 R U N) (M.add N L):=by
  refine ⟨append_block3331 F H s R U N L hr.1 hu.1,?_⟩
  intro j hj
  by_cases h:strict M j N
  · obtain ⟨b,k,hk,hlo,hhi,hbound,hc⟩:=hr.2 j h
    refine ⟨b,k,hk,hlo,hhi,le_trans F H s _ _ _ hbound (F.B8 _ _),?_⟩
    exact clause_grammar_congrI F H s k _ _ (fun i c=>(old_window3331 F H s R U N b k hbound i c).symm) hc
  · have hlo:M.le N j:=by
      rcases F.B10 N j with h'|h'
      · exact h'
      · by_cases he:j=N
        · rw [he];exact le_refl F _
        · exact False.elim (h ⟨h',he⟩)
    exact ⟨N,L,hp,hlo,hj,le_refl F _,clause_grammar_congrI F H s L _ _
      (fun i c=>(new_window3331 F H s R U N L hr.1 hu.1 i c).symm) hu⟩

theorem append_owners3331(R U:M.Num→M.Num→Prop)(N L b k:M.Num)
    (hr:GlobalRawGrammar M R N)(hu:ClauseGrammarI M L U)
    (hp:strict M M.zero L)
    (hg:ClauseGrammarI M k (RawWindowCode M (appendStream3331 R U N) b k)):
    (M.le (M.add b k) N∧ClauseGrammarI M k (RawWindowCode M R b k))∨(b=N∧k=L):=by
  have hA:=append_grammar3331 F H s R U N L hr hu hp
  have ho:=clause_window_open_global3331 F H s _ _ _ hg
  have hb:strict M b (M.add N L):=by simpa [zero_add F H s] using (hA.1.1 b _ ho).2
  have hpk:=clause_window_positive3331 F H s _ _ _ hg
  have hin:strict M b (M.add b k):=lt_add_positiveI F H s b k hpk
  by_cases h:strict M b N
  · obtain ⟨d,K,hK,hlo,hhi,hbound,hc⟩:=hr.2 b h
    have hg':ClauseGrammarI M K (RawWindowCode M (appendStream3331 R U N) d K):=
      clause_grammar_congrI F H s K _ _ (fun i c=>(old_window3331 F H s R U N d K hbound i c).symm) hc
    obtain ⟨rfl,rfl⟩:=clause_owner_unique3331 F H s _ b k d K b hg hg'
      (le_refl F _) hin hlo hhi
    exact Or.inl ⟨hbound,hc⟩
  · have hlo:M.le N b:=by
      rcases F.B10 N b with h'|h'
      · exact h'
      · by_cases he:b=N
        · rw [he];exact le_refl F _
        · exact False.elim (h ⟨h',he⟩)
    have hg':ClauseGrammarI M L (RawWindowCode M (appendStream3331 R U N) N L):=
      clause_grammar_congrI F H s L _ _ (fun i c=>(new_window3331 F H s R U N L hr.1 hu.1 i c).symm) hu
    exact Or.inr (clause_owner_unique3331 F H s _ b k N L b hg hg' (le_refl F _) hin hlo hb)

#print axioms shifted_block3331
#print axioms append_block3331
#print axioms old_window3331
#print axioms new_window3331
#print axioms append_grammar3331
#print axioms append_owners3331
end PaperI.PrefixReverse.Z3331
