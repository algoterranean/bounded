import TruePrefix3526
namespace G3510
open G3446 G3494 G3502
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVLiteralGrammar
open ATG.PaperII.BinarySharpSAT1071
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
noncomputable section
set_option maxHeartbeats 4000000

variable {P:Structure}(HU:UOpen P)(H:SmallFacts P)
variable (HV:Satisfies (lenModel P H) V0.Axiom)
include H HU HV

-- These are exactly G3502 comparisons after replacing only the former
-- use of SigmaOneInd by the actual formed prefix output in UOpen.
theorem true_clock_larger (b c t d:(lenModel P H).Num)(W:(lenModel P H).Str)(hbc:(lenModel P H).le b c)
    (h:ClockRect (lenModel P H) b t d W):∃V:(lenModel P H).Str,ClockRect (lenModel P H) c t d V:=by
  let ss:SEnv (lenModel P H):=fun _=>W
  let F:=basic_facts (lenModel P H) HV ss
  obtain ⟨hpre,hend⟩:=(rect_prefix (lenModel P H) b t d W).mp h
  obtain ⟨V,hV⟩:=true_open_prefix_total HU H c t d hpre.2.2.1
  have hcmp:=row_compare_same (lenModel P H) HV b c t d W V hbc hpre hV d (le_refl F _)
  obtain ⟨v,hv,hr⟩:=hV.2.2.2.2.1 d (le_refl F _)
  have hbit:CBit (lenModel P H) t V d v:=(hr v hv).mpr rfl
  have he:v=t:=F.B7 _ _ hv (hcmp t (le_refl F _) v hv hend hbit)
  exact ⟨V,(rect_prefix (lenModel P H) c t d V).mpr ⟨hV,he ▸ hbit⟩⟩

theorem true_clock_smaller_squared (b c t d:(lenModel P H).Num)(W:(lenModel P H).Str)(hb:(lenModel P H).le (lenModel P H).one b)
    (hcb:(lenModel P H).le c ((lenModel P H).mul b b))(h:ClockRect (lenModel P H) c t d W):∃V:(lenModel P H).Str,ClockRect (lenModel P H) b t (double (lenModel P H) d) V:=by
  let ss:SEnv (lenModel P H):=fun _=>W
  let F:=basic_facts (lenModel P H) HV ss
  obtain ⟨hpre,hend⟩:=(rect_prefix (lenModel P H) c t d W).mp h
  obtain ⟨V,hV⟩:=true_open_prefix_total HU H b t (double (lenModel P H) d) hpre.2.2.1
  have hcmp:=row_compare_double (lenModel P H) HV b c t d W V hb hcb hpre hV d (le_refl F _)
  obtain ⟨v,hv,hr⟩:=hV.2.2.2.2.1 (double (lenModel P H) d) (le_refl F _)
  have hbit:CBit (lenModel P H) t V (double (lenModel P H) d) v:=(hr v hv).mpr rfl
  have he:v=t:=F.B7 _ _ hv (hcmp t (le_refl F _) v hv hend hbit)
  exact ⟨V,(rect_prefix (lenModel P H) b t (double (lenModel P H) d) V).mpr ⟨hV,he ▸ hbit⟩⟩

theorem true_offset_2_to_3 (v:Bool)(E F:(lenModel P H).Str)(d:(lenModel P H).Num)(h:ClockedTerminalI (lenModel P H) v E F d):
    OffsetClocked (lenModel P H) v E F d 3:=by
  obtain ⟨t,q,b,n,Z,W,ht,hc⟩:=h
  obtain ⟨_,hbc,_⟩:=base_2_3 (lenModel P H) HV (fun _=>F) n
  obtain ⟨V,hV⟩:=true_clock_larger HU H HV _ _ _ _ W hbc ((clockRect_clockNums (lenModel P H) n t d W).mp hc)
  exact ⟨t,q,b,n,Z,V,ht,(clockRect_exact (lenModel P H) _ _ _ _).mpr hV⟩

theorem true_offset_3_to_2 (v:Bool)(E F:(lenModel P H).Str)(d:(lenModel P H).Num)(h:OffsetClocked (lenModel P H) v E F d 3):
    ClockedTerminalI (lenModel P H) v E F (double (lenModel P H) d):=by
  obtain ⟨t,q,b,n,Z,W,ht,hc⟩:=h
  obtain ⟨hb,_,hcb⟩:=base_2_3 (lenModel P H) HV (fun _=>F) n
  obtain ⟨V,hV⟩:=true_clock_smaller_squared HU H HV _ _ _ _ W hb hcb ((clockRect_exact (lenModel P H) _ _ _ _).mp hc)
  exact ⟨t,q,b,n,Z,V,ht,(clockRect_clockNums (lenModel P H) n t (double (lenModel P H) d) V).mpr hV⟩

theorem true_offset_D_equiv:OffsetI (lenModel P H) 3↔OrdinaryTDecI (lenModel P H):=by
  constructor
  · rintro ⟨E,d,hd,hE,h⟩
    let ss:SEnv (lenModel P H):=fun _=>E
    let B:=basic_facts (lenModel P H) HV ss
    have hdd:(lenModel P H).le (lenModel P H).one (double (lenModel P H) d):=le_trans B HV ss _ _ _ hd (B.B8 d d)
    refine ⟨E,double (lenModel P H) d,hdd,hE,?_⟩
    intro F hF
    rcases h F hF with ⟨hc,hs⟩|⟨hc,hs⟩
    · exact Or.inl ⟨true_offset_3_to_2 HU H HV true E F d hc,hs⟩
    · exact Or.inr ⟨true_offset_3_to_2 HU H HV false E F d hc,hs⟩
  · rintro ⟨E,d,hd,hE,h⟩
    refine ⟨E,d,hd,hE,?_⟩
    intro F hF
    rcases h F hF with ⟨hc,hs⟩|⟨hc,hs⟩
    · exact Or.inl ⟨true_offset_2_to_3 HU H HV true E F d hc,hs⟩
    · exact Or.inr ⟨true_offset_2_to_3 HU H HV false E F d hc,hs⟩

theorem binary_true_offset_equiv:
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryOffset3↔ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec:=by
  unfold BinaryOffset3 BinaryTDec
  refine (literal_closed_exact P H _).trans ((offset_formula_exact (lenModel P H) HV _ _ 3).trans ?_)
  exact (true_offset_D_equiv HU H HV).trans ((OrdinaryTDecFormula_sem (lenModel P H) HV _ _).symm.trans (literal_closed_exact P H _).symm)

#print axioms true_clock_larger
#print axioms true_clock_smaller_squared
#print axioms true_offset_2_to_3
#print axioms true_offset_3_to_2
#print axioms true_offset_D_equiv
#print axioms binary_true_offset_equiv
end
end G3510
