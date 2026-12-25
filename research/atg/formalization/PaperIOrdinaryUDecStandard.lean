import PaperIOrdinaryRawSemantic

/-! Close the arbitrary standard old-language parser correspondence,
hence actual standard truth and two-sided independence for clock-free
ordinary UDec, with no assumption on P vs NP. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace PaperI.OrdinaryUDecStandard
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.PaperII
open PaperI.Native PaperI.NativeFormula PaperI.PrefixStandard PaperI.PrefixVerifier PaperI.PrefixReverse
open PaperI.OrdinaryVerifier PaperI.OrdinaryRawSemantic PaperI.StandardCNFRecovery
open PaperI.NativeSATStandardBridge PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.AdviceTheory ATG.GuardedSubpowerDiagonal ATG.GuardedAdviceHull
noncomputable section

abbrev SModel:=stdCanonical

theorem ordinarySat_semantic {V : SModel.Str} {N : Nat} {f : CNF}
    (hL:V.val.length=3*N+1) (hm:bitAt V.val (3*N))
    (hg:GlobalRawGrammar SModel (GlobalRawCode SModel V N) N)
    (hd:CNFData (GlobalRawCode SModel V N) 0 N f)
    (he:V.val=encodeCNF f) :
    OrdinarySatI SModel V ↔ ∃ a : Bits,semanticVerify f a=true := by
  constructor
  · rintro ⟨A,hA⟩
    change Eval SModel _ _ actualRawVerifierFormula ∨ Eval SModel _ _ emptyCase at hA
    rcases hA with hA|hA
    · let s:=rawInputs SModel V A
      let BF:=basic_facts SModel std_satisfies_V0 s
      obtain ⟨N',h⟩:=(actualRawVerifierFormula_semI BF std_satisfies_V0 s (fun _=>SModel.zero)).mp hA
      have h3 : (show Nat from nv SModel 3)=3 := std_nvI 3
      have hn : N'=N := by
        have hl:=h.1
        let n' : Nat:=N'
        change V.val.length=(show Nat from nv SModel 3)*n'+1 at hl
        rw [h3] at hl
        have hEq:n'=N := by omega
        exact hEq
      rw [hn] at h
      exact raw_verifier_standard_sound hd h
    · have hv : V.val.length=1 := hA.1
      have hn : N=0 := by omega
      have hf:f=[] := rawData_nonempty hd hn
      subst f
      exact ⟨[],by decide⟩
  · rintro ⟨a,ha⟩
    by_cases hf:f=[]
    · subst f
      let A : SModel.Str:=⟨[true],std_mark_canon []⟩
      refine ⟨A,Or.inr ?_⟩
      have he':V.val=[true] := he
      change V.val.length=1 ∧ bitAt V.val 0 ∧ A.val.length=1 ∧ bitAt A.val 0
      rw [he']
      simp [A,bitAt]
    · obtain ⟨hlen,hbody⟩:=(Selector.semantic_iff f a).mp ha
      have hpos : 0<formulaWidth f := by
        obtain ⟨c,cs,hc⟩:=List.exists_cons_of_ne_nil hf
        have hm:c∈f := by rw [hc];simp
        obtain ⟨l,hl,ht⟩:=hbody c hm
        have hp:=Selector.literal_lt_width hm hl
        omega
      obtain ⟨A,hA⟩:=raw_verifier_standard_complete hd hL hm hg a ha hpos
      let s:=rawInputs SModel V A
      let BF:=basic_facts SModel std_satisfies_V0 s
      exact ⟨A,Or.inl ((actualRawVerifierFormula_semI BF std_satisfies_V0 s (fun _=>SModel.zero)).mpr ⟨N,hA⟩)⟩

theorem actual_ordinary_parser_exact : OrdinaryParserExact := by
  intro V hV
  obtain ⟨N,f,hL,hm,hg,hd,he⟩:=recover_valid V hV
  refine ⟨f,he,(ordinarySat_semantic hL hm hg hd he).trans ?_⟩
  rw [he]
  apply exists_congr
  intro a
  rw [RawParser.verify,RawParser.parse_complete,show RawParser.stripMarker (mark a)=some a from (RawParser.stripMarker_iff _ _).mpr rfl]

theorem standard_ordinary_UDec (n : NEnv SModel) (s : SEnv SModel) :
    Holds SModel n s OrdinaryUDecFormula :=
  standard_ordinary_UDec_of_parser actual_ordinary_parser_exact n s

theorem ordinary_UDec_independent_full_subpower (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    ¬Provable (theory p subpowerGuards) OrdinaryUDecFormula ∧
      ¬Provable (theory p subpowerGuards) (.not OrdinaryUDecFormula) := by
  have h:=ordinary_actual_full_subpower_nonproof p q hpq
  have hs:=std_satisfies_theory p (Fact.out : Nat.Prime p).pos subpowerGuards
  let n : NEnv SModel:=fun _=>SModel.zero
  let s : SEnv SModel:=fun _=>⟨[],Or.inl rfl⟩
  exact ⟨h.1,fun d=>theorem_sound d _ hs n s (standard_ordinary_UDec n s)⟩

#print axioms ordinarySat_semantic
#print axioms actual_ordinary_parser_exact
#print axioms standard_ordinary_UDec
#print axioms ordinary_UDec_independent_full_subpower
end
end PaperI.OrdinaryUDecStandard
