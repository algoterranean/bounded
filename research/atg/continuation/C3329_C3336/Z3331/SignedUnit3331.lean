import PaperIPrefixReverse
namespace PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixBudget
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s
def SignedUnit3331 (M : Model) (n pol j c : M.Num) : Prop :=
  (j=M.zero∧c=M.zero)∨(∃ off,j=M.add M.one off∧MLitAt M n pol off c)∨
    (j=M.add n (nv M 4)∧c=M.one)

theorem signedUnitGrammar3331 (n pol : M.Num) (hp:pol=M.zero∨pol=M.one) : ClauseGrammarI M (M.add n (nv M 5)) (SignedUnit3331 M n pol) := by
  let Q:=SignedUnit3331 M n pol
  let L:=M.add n (nv M 5)
  let endp:=M.add n (nv M 4)
  have he : L=suc M endp := by unfold L endp suc;rw [add_assoc F H s,←nv_one F H s,nv_add F]
  have h1:=singleBlockOK M F M.zero M.zero
  have h2:=litBlockOK F H s M.one n pol hp
  have h12:=block_appendI F H s M.zero M.one (litLenI M n) _ _ h1 (by simpa [zero_add F H s] using h2)
  have hend : M.add M.one (litLenI M n)=endp := by
    unfold litLenI endp;rw [add_comm F H s M.one _,add_assoc F H s,←nv_one F H s,nv_add F]
  rw [hend] at h12
  have h3:=singleBlockOK M F endp M.one
  have h123:=block_appendI F H s M.zero endp M.one _ _ h12 (by simpa [zero_add F H s] using h3)
  have he' : L=M.add endp M.one := he
  rw [←he'] at h123
  have hQ : BlockOK M M.zero L Q := by
    exact ⟨fun j c h=>h123.1 _ _ (by simpa only [Q,SignedUnit3331,or_assoc] using h),
      fun j h0 h1=>by obtain ⟨c,hc⟩:=h123.2.1 _ h0 h1;exact ⟨c,by simpa only [Q,SignedUnit3331,or_assoc] using hc⟩,
      fun j c c' h h'=>h123.2.2 _ _ _ (by simpa only [Q,SignedUnit3331,or_assoc] using h) (by simpa only [Q,SignedUnit3331,or_assoc] using h')⟩
  have hopen : Q M.zero M.zero:=Or.inl ⟨rfl,rfl⟩
  have hclose : Q endp M.one:=Or.inr (Or.inr ⟨rfl,rfl⟩)
  have hlit : RawLiteralI M Q M.one n pol := by
    apply rawLiteral_from_litAt F _ _ _ _ hp
    intro off c h;exact Or.inr (Or.inl ⟨off,rfl,h⟩)
  obtain ⟨hlo,hhi⟩:=lit_inside_clauseI F H s Q L endp M.one n pol hQ he.symm hopen hclose hlit
  refine ⟨hQ,endp,he.symm,hopen,hclose,?_⟩
  intro j c h
  rcases h with h|⟨off,hj,h⟩|h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨M.one,n,pol,hlit,hlo,hj ▸ F.B8 _ _,hj ▸ add_le_add_left F H s _ _ _ (litAt_spanI F H s _ _ _ _ h),hhi⟩)
  · exact Or.inr (Or.inl h)

theorem signedUnitLiteral3331 (n pol : M.Num) (hp:pol=M.zero∨pol=M.one)
    (i m p:M.Num) (h:RawLiteralI M (SignedUnit3331 M n pol) i m p):
    i=M.one∧m=n∧p=pol:=by
  have hQ:=(signedUnitGrammar3331 F H s n pol hp).1
  have hlit : RawLiteralI M (SignedUnit3331 M n pol) M.one n pol := by
    apply rawLiteral_from_litAt F _ _ _ _ hp
    intro off c h;exact Or.inr (Or.inl ⟨off,rfl,h⟩)
  have hpp : p=M.zero∨p=M.one := by rcases h.1 with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]
  have hS : SignedUnit3331 M n pol i (if p=M.zero then nv M 3 else nv M 2) := by
    rcases h.1 with ⟨rfl,hsign⟩|⟨rfl,hsign⟩
    · simpa using hsign
    · simpa [one_ne_zero F H s] using hsign
  rcases hS with ⟨_,hc⟩|⟨off,hi,hS⟩|⟨_,hc⟩
  · split at hc <;> exact False.elim (nv_ne F _ 0 (by decide) hc)
  · obtain ⟨hoff,_⟩:=litAt_sign_inv F H s _ _ _ _ hpp hS
    rw [hoff,F.B3] at hi
    subst i
    exact ⟨rfl,rawLiteral_name_unique F H s _ _ _ _ _ _ hQ.2.2 h hlit⟩
  · rw [←nv_one F H s] at hc
    split at hc <;> exact False.elim (nv_ne F _ 1 (by decide) hc)

theorem signedUnitHit3331 (n pol : M.Num) (hp:pol=M.zero∨pol=M.one)
    (a:M.Num→Prop) : RawHitI M (SignedUnit3331 M n pol) a↔(a n↔pol=M.one):=by
  constructor
  · rintro ⟨i,m,p,hl,h⟩
    obtain ⟨_,rfl,rfl⟩:=signedUnitLiteral3331 F H s n pol hp i m p hl
    exact h
  · intro ha
    refine ⟨M.one,n,pol,?_,ha⟩
    apply rawLiteral_from_litAt F _ _ _ _ hp
    intro off c h;exact Or.inr (Or.inl ⟨off,rfl,h⟩)

-- A literal span cannot contain a delimiter token: each offset belongs
-- to the sign, stroke interval, or terminator.
theorem literal_no_delimiter3331 (Q:M.Num→M.Num→Prop)
    (hu:∀j a b,Q j a→Q j b→a=b)
    (i n p j c:M.Num) (hl:RawLiteralI M Q i n p)
    (hlo:M.le i j) (hhi:M.le j (M.add i (M.add n (nv M 2))))
    (hj:Q j c):c≠M.zero∧c≠M.one:=by
  obtain ⟨off,he⟩:=(le_difference F H s i j).mp hlo
  have hlim:=le_cancel_add_left F H s i off (M.add n (nv M 2)) (he.symm ▸ hhi)
  subst j
  have hcode : c=nv M 2∨c=nv M 3∨c=nv M 4∨c=nv M 5:=by
    by_cases ho:off=M.zero
    · subst off; rw [F.B3] at hj
      rcases hl.1 with ⟨_,hs⟩|⟨_,hs⟩
      · exact Or.inr (Or.inl (hu _ _ _ hj hs))
      · exact Or.inl (hu _ _ _ hj hs)
    · by_cases he:off=M.add n (nv M 2)
      · subst off; exact Or.inr (Or.inr (Or.inr (hu _ _ _ hj hl.2.1)))
      · have hlower : M.le M.one off := by
          have h:=suc_le_of_strict F _ _ ⟨F.B9 off,Ne.symm ho⟩
          simpa [suc,zero_add F H s] using h
        have hupper : M.le off (suc M n) := by
          rw [slot_widthI F H s] at hlim he
          exact (F.B11 _ _).mpr ⟨hlim,he⟩
        exact Or.inr (Or.inr (Or.inl (hu _ _ _ hj (hl.2.2 off hlower hupper))))
  rcases hcode with rfl|rfl|rfl|rfl <;> exact ⟨nv_ne F _ 0 (by decide),fun h=>nv_ne F _ 1 (by decide) (h.trans (nv_one F H s).symm)⟩

-- Any opening token is at the unique local start; any closing token is
-- at the exact local end. This follows from the real literal-span grammar.
theorem clause_open3331 (Q:M.Num→M.Num→Prop) (L j:M.Num)
    (hg:ClauseGrammarI M L Q) (hj:Q j M.zero):j=M.zero:=by
  obtain ⟨hB,endp,hend,hopen,hclose,hcov⟩:=hg
  rcases hcov j M.zero hj with h|h|⟨i,n,p,hl,_,hlo,hhi,_⟩
  · exact h.1
  · exact False.elim (one_ne_zero F H s h.2.symm)
  · exact False.elim ((literal_no_delimiter3331 F H s Q hB.2.2 i n p j M.zero hl hlo hhi hj).1 rfl)

theorem clause_close3331 (Q:M.Num→M.Num→Prop) (L j:M.Num)
    (hg:ClauseGrammarI M L Q) (hj:Q j M.one):suc M j=L:=by
  obtain ⟨hB,endp,hend,hopen,hclose,hcov⟩:=hg
  rcases hcov j M.one hj with h|h|⟨i,n,p,hl,_,hlo,hhi,_⟩
  · exact False.elim (one_ne_zero F H s h.2)
  · exact h.1 ▸ hend
  · exact False.elim ((literal_no_delimiter3331 F H s Q hB.2.2 i n p j M.one hl hlo hhi hj).2 rfl)

#print axioms signedUnitGrammar3331
#print axioms signedUnitLiteral3331
#print axioms signedUnitHit3331
#print axioms literal_no_delimiter3331
#print axioms clause_open3331
#print axioms clause_close3331
end PaperI.PrefixReverse.Z3331
