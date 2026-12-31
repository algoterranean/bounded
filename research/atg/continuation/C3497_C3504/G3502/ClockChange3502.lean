import PrefixTotal3502
import RowCompare3502
namespace G3502
open G3494 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.ActualDecisionSyntax PaperI.PrefixInternal PaperI.PrefixAcquire
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 3000000

theorem clock_larger (M:Model)(HV:Satisfies M V0.Axiom)(HI:SigmaOneInd M)
    (b c t d:M.Num)(W:M.Str)(hbc:M.le b c)(h:ClockRect M b t d W):
    ∃V:M.Str,ClockRect M c t d V:=by
  let ss:SEnv M:=fun _=>W
  let F:=basic_facts M HV ss
  obtain ⟨hpre,hend⟩:=(rect_prefix M b t d W).mp h
  obtain ⟨V,hV⟩:=prefix_total M HV HI c t d hpre.2.2.1 W
  have hcmp:=row_compare_same M HV b c t d W V hbc hpre hV d (le_refl F _)
  obtain ⟨v,hv,hr⟩:=hV.2.2.2.2.1 d (le_refl F _)
  have hbit: CBit M t V d v:=(hr v hv).mpr rfl
  have he:v=t:=F.B7 _ _ hv (hcmp t (le_refl F _) v hv hend hbit)
  exact ⟨V,(rect_prefix M c t d V).mpr ⟨hV,he ▸ hbit⟩⟩

theorem clock_smaller_squared (M:Model)(HV:Satisfies M V0.Axiom)(HI:SigmaOneInd M)
    (b c t d:M.Num)(W:M.Str)(hb:M.le M.one b)(hcb:M.le c (M.mul b b))
    (h:ClockRect M c t d W):
    ∃V:M.Str,ClockRect M b t (double M d) V:=by
  let ss:SEnv M:=fun _=>W
  let F:=basic_facts M HV ss
  obtain ⟨hpre,hend⟩:=(rect_prefix M c t d W).mp h
  obtain ⟨V,hV⟩:=prefix_total M HV HI b t (double M d) hpre.2.2.1 W
  have hcmp:=row_compare_double M HV b c t d W V hb hcb hpre hV d (le_refl F _)
  obtain ⟨v,hv,hr⟩:=hV.2.2.2.2.1 (double M d) (le_refl F _)
  have hbit:CBit M t V (double M d) v:=(hr v hv).mpr rfl
  have he:v=t:=F.B7 _ _ hv (hcmp t (le_refl F _) v hv hend hbit)
  exact ⟨V,(rect_prefix M b t (double M d) V).mpr ⟨hV,he ▸ hbit⟩⟩

-- No source code/trace alteration, only polynomial runtime base.
theorem base_2_3 (M:Model)(HV:Satisfies M V0.Axiom)(s:SEnv M)(n:M.Num):
    let b:=M.add n (nv M 2)
    let c:=M.add n (nv M 3)
    M.le M.one b∧M.le b c∧M.le c (M.mul b b):=by
  let F:=basic_facts M HV s
  let b:=M.add n (nv M 2)
  let c:=M.add n (nv M 3)
  have h2:M.le (nv M 2) b:=by unfold b;rw [add_comm F HV s];exact F.B8 _ _
  have h1:M.le M.one b:=le_trans F HV s _ _ _
    (by rw [←nv_one F HV s];exact nv_le F 1 2 (by decide)) h2
  have hc:c=suc M b:=by unfold c b;rw [nv_suc (M:=M) 2,F.B4]
  have hd:M.le (double M b) (M.mul b b):=by
    unfold double
    rw [←doubleI F HV s b]
    exact mul_mono F HV s _ _ _ h2
  refine ⟨h1,?_,?_⟩
  · change M.le b c
    rw [hc];exact le_suc F _ _ (le_refl F _)
  · change M.le c (M.mul b b)
    rw [hc];exact le_trans F HV s _ _ _ (add_le_add_left F HV s _ _ _ h1) hd

-- General shift in input-size base; actual trace dimensions all retained.
def OffsetClocked (M:Model)(v:Bool)(E F:M.Str)(d:M.Num)(k:Nat):Prop:=
  ∃t q b n:M.Num,∃Z W:M.Str,
    Eval M (terminalNums M q b n t) (terminalStrings M E F Z) (PaperI.TerminalFormula.firstRecord v)∧
    Eval M (baseEnv M (M.add n (nv M k)) t d) (fun _=>W) clockFormula

theorem offset2_exact (M:Model)(v:Bool)(E F:M.Str)(d:M.Num):
    OffsetClocked M v E F d 2↔ClockedTerminalI M v E F d:=by rfl

theorem offset_2_to_3 (M:Model)(HV:Satisfies M V0.Axiom)(HI:SigmaOneInd M)
    (v:Bool)(E F:M.Str)(d:M.Num)(h:ClockedTerminalI M v E F d):
    OffsetClocked M v E F d 3:=by
  obtain ⟨t,q,b,n,Z,W,ht,hc⟩:=h
  obtain ⟨_,hbc,_⟩:=base_2_3 M HV (fun _=>F) n
  obtain ⟨V,hV⟩:=clock_larger M HV HI _ _ _ _ W hbc ((clockRect_clockNums M n t d W).mp hc)
  exact ⟨t,q,b,n,Z,V,ht,(clockRect_exact M _ _ _ _).mpr hV⟩

theorem offset_3_to_2 (M:Model)(HV:Satisfies M V0.Axiom)(HI:SigmaOneInd M)
    (v:Bool)(E F:M.Str)(d:M.Num)(h:OffsetClocked M v E F d 3):
    ClockedTerminalI M v E F (double M d):=by
  obtain ⟨t,q,b,n,Z,W,ht,hc⟩:=h
  obtain ⟨hb,_,hcb⟩:=base_2_3 M HV (fun _=>F) n
  obtain ⟨V,hV⟩:=clock_smaller_squared M HV HI _ _ _ _ W hb hcb ((clockRect_exact M _ _ _ _).mp hc)
  exact ⟨t,q,b,n,Z,V,ht,(clockRect_clockNums M n t (double M d) V).mpr hV⟩

#print axioms clock_larger
#print axioms clock_smaller_squared
#print axioms base_2_3
#print axioms offset2_exact
#print axioms offset_2_to_3
#print axioms offset_3_to_2
end G3502
