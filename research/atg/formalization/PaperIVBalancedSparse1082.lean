import PaperIVBalancedIncidence1082

/-! Literal three-way incidence promise for the ACTUAL emitted
rectangular coefficient word, in every bare V0 model. Source row width
≤3 is the only sparsity premise; old coordinate degree is unrestricted.
No rank/count enumeration occurs in the model argument. -/
namespace ATG.PaperIVBalanced1082
open ATG.TwoSorted FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1081 PaperIVBalanced1079

theorem actual_emitted_rowWidth (M : Model) (HV : Satisfies M V0.Axiom)
    (r m rp : M.Num) (I O W : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O)
    (hI : Eval M (fun i=>if i=0 then r else m) (fun i=>if i=0 then I else W) rowWidth) :
    Eval M (fun i=>if i=0 then rp else outRowsM M r m) (fun i=>if i=0 then O else W) rowWidth := by
  let s : SEnv M:=fun _=>I
  rw [rowWidth_semantics] at hI ⊢
  simp only [if_true,if_false,Nat.one_ne_zero] at hI ⊢
  intro k hk hks a ha b hb c hc d hd hdist hocc
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩:=hdist
  obtain ⟨hoa,hob,hoc,hod⟩:=hocc
  rcases emitted_row_coverage M HV s r m k hks with hk'|⟨u,hu,v,hv,he⟩
  · obtain ⟨a',ha',hea,hA⟩:=(source_occ_iff M HV s r m rp k a I O hD hO hk' ha).mp hoa
    obtain ⟨b',hb',heb,hB⟩:=(source_occ_iff M HV s r m rp k b I O hD hO hk' hb).mp hob
    obtain ⟨c',hc',hec,hC⟩:=(source_occ_iff M HV s r m rp k c I O hD hO hk' hc).mp hoc
    obtain ⟨d',hd',hed,hD'⟩:=(source_occ_iff M HV s r m rp k d I O hD hO hk' hd).mp hod
    have hdist' : DistinctFour a' b' c' d' :=
      ⟨fun h=>hab (hea.trans ((congrArg (rectPosM M r (suc M k)) h).trans heb.symm)),
        fun h=>hac (hea.trans ((congrArg (rectPosM M r (suc M k)) h).trans hec.symm)),
        fun h=>had (hea.trans ((congrArg (rectPosM M r (suc M k)) h).trans hed.symm)),
        fun h=>hbc (heb.trans ((congrArg (rectPosM M r (suc M k)) h).trans hec.symm)),
        fun h=>hbd (heb.trans ((congrArg (rectPosM M r (suc M k)) h).trans hed.symm)),
        fun h=>hcd (hec.trans ((congrArg (rectPosM M r (suc M k)) h).trans hed.symm))⟩
    exact hI k hk'.1 hk' a' ha' b' hb' c' hc' d' hd' hdist' ⟨hA,hB,hC,hD'⟩
  · rw [he] at hoa hob hoc hod
    have hA:=(link_occ_iff M HV s r m rp u v a I O hD hO hu hv ha).mp hoa
    have hB:=(link_occ_iff M HV s r m rp u v b I O hD hO hu hv hb).mp hob
    have hC:=(link_occ_iff M HV s r m rp u v c I O hD hO hu hv hc).mp hoc
    have hD':=(link_occ_iff M HV s r m rp u v d I O hD hO hu hv hd).mp hod
    exact four_cannot_use_three a b c d (rectPosM M r u v) (rectPosM M r (suc M u) v)
      (rectPosM M r u v) ⟨hab,hac,had,hbc,hbd,hcd⟩ (hA.elim Or.inl (fun h=>Or.inr (Or.inl h)))
      (hB.elim Or.inl (fun h=>Or.inr (Or.inl h)))
      (hC.elim Or.inl (fun h=>Or.inr (Or.inl h)))
      (hD'.elim Or.inl (fun h=>Or.inr (Or.inl h)))

theorem three_touch_labels (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m rp a b : M.Num) (I O : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) (ha : M.le a m) (hb : M.le b r) :
    ∃ x y z,∀ k,strict M k (outRowsM M r m)→OccM M rp k (rectPosM M r a b) O→
      k=x ∨ k=y ∨ k=z := by
  let F:=basic_facts M HV s
  by_cases ha0 : a=M.zero
  · refine ⟨M.add m (rectPosM M r a b),M.zero,M.zero,?_⟩
    intro k hk h
    rcases touch_rows_cases M HV s r m rp a b k I O hD hO ha hb hk h with h|h|h
    · obtain ⟨p,he,_⟩:=h
      exact False.elim (F.B1 p (he.symm.trans ha0))
    · exact Or.inl h
    · obtain ⟨p,he,_⟩:=h
      exact False.elim (F.B1 p (he.symm.trans ha0))
  · obtain ⟨p,hp,he⟩:=F.B12 a ha0
    refine ⟨p,M.add m (rectPosM M r a b),M.add m (rectPosM M r p b),?_⟩
    intro k hk h
    rcases touch_rows_cases M HV s r m rp a b k I O hD hO ha hb hk h with h|h|h
    · obtain ⟨p',he',hk'⟩:=h
      have hp' := F.B2 _ _ (he'.symm.trans he.symm)
      exact Or.inl (hk'.trans hp')
    · exact Or.inr (Or.inl h)
    · obtain ⟨p',he',hk'⟩:=h
      have hp':=F.B2 _ _ (he'.symm.trans he.symm)
      exact Or.inr (Or.inr (by rwa [hp'] at hk'))

theorem actual_emitted_coordinateDegree (M : Model) (HV : Satisfies M V0.Axiom)
    (r m rp : M.Num) (I O W : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) :
    Eval M (fun i=>if i=0 then rp else outRowsM M r m) (fun i=>if i=0 then O else W) coordinateDegree := by
  let s : SEnv M:=fun _=>I
  let F:=basic_facts M HV s
  rw [coordinateDegree_semantics]
  simp only [if_true,if_false,Nat.one_ne_zero]
  intro i hi a ha b hb c hc d hd hfour hocc
  obtain ⟨⟨ha',hb',hc',hd'⟩,hdist⟩:=hfour
  obtain ⟨hoa,hob,hoc,hod⟩:=hocc
  have hi' := (F.B11 _ _).mp hi
  rw [hD] at hi'
  obtain ⟨u,hu,v,hv,he⟩:=emitted_coordinate_coverage M HV s r m i hi'
  subst i
  obtain ⟨x,y,z,hlabels⟩:=three_touch_labels M HV s r m rp u v I O hD hO hu hv
  exact four_cannot_use_three a b c d x y z hdist (hlabels a ha' hoa) (hlabels b hb' hob)
    (hlabels c hc' hoc) (hlabels d hd' hod)

theorem actual_emitted_sparseInput (M : Model) (HV : Satisfies M V0.Axiom)
    (r m rp : M.Num) (I O W : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O)
    (hI : Eval M (fun i=>if i=0 then r else m) (fun i=>if i=0 then I else W) rowWidth) :
    Eval M (fun i=>if i=0 then rp else outRowsM M r m) (fun i=>if i=0 then O else W) sparseInput :=
  ⟨actual_emitted_rowWidth M HV r m rp I O W hD hO hI,
   actual_emitted_coordinateDegree M HV r m rp I O W hD hO⟩
end ATG.PaperIVBalanced1082
