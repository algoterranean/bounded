import TraceUnique3269
namespace ATG.PAResearch.L3269
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem prefixFromTrace3269(q b n T e W F:A.α)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .decision)):
    PrefixGood3253 A P q b n T T e W F:=by
  have hStat:Static3229 A P q b e W:=(formula_local _ (staticFormula_scoped .decision)
      (n:=stepEnvI M q b n T A.zero A.zero) (n':=fun i=>if i=0 then q else b)
      (s:=stringsI M e W F) (s':=fun i=>if i=0 then e else W)
      (by intro j hj;interval_cases j<;>rfl) (by intro j hj;interval_cases j<;>rfl)).mp h.1
  obtain ⟨hF,hF',hW,hW',hinit,hshape,hstep⟩:=(bodyExact3229 A P q b n T e W F).mp h.2
  exact ⟨hStat,hF,hF',hW,hW',hinit,hshape,hstep⟩
include P in
theorem timeoutNoTerminal3269(q b n T e W F d:A.α)
    (hW:PrefixGood3253 A P q b n T T e W F)
    (hT:PowGraph A P (A.add n (twoA A)) d T)
    (hl:∀i,leP A i T→LiveAt3261 A P q b n T W i)(v:Bool):
    ¬NumericTerminal A P v e F d:=by
  intro ht
  obtain ⟨t,q',b',n',V,hrec,u,hU,htu⟩:=(actual_terminal_iff_power A P v e F d).mp ((numeric_terminal_exact A P v e F d).mp ht)
  have hEq:Eval M (stepEnvI M q' b' n' t A.zero A.zero) (stringsI M e V F) (firstRecord v):=by
    apply (formula_local _ (firstRecord_scoped v) _ _).mp hrec
    all_goals intro i hi <;> interval_cases i <;> rfl
  obtain ⟨hvalid,⟨hpos,hlive⟩,hflag⟩:=(firstRecordExact3229 A P q' b' n' t e V F v).mp hEq
  have hV:=prefixFromTrace3269 A P q' b' n' t e V F hvalid
  obtain ⟨hq,hb⟩:=headerWidthUnique3229 A P q b q' b' e W V hW.static hV.static
  have hn:n=n':=(C).inj _ _ (hW.lenF.symm.trans hV.lenF)
  subst q';subst b';subst n'
  obtain ⟨y,hy,hu⟩:=pow_graph_total_unique A P (A.add n (twoA A)) d
  have he:u=T:=(hu u hU).trans (hu T hT).symm
  subst u
  have hsame:=traceUnique3269 A P q b n T t e W V F htu hW hV hlive t (le_refl A C _)
  have hstate:leP A (if v then q else sc M q) (sc M q):=by
    cases v
    · exact le_refl A C _
    · rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  have hf:=(hsame.state _ hstate).mpr hflag
  cases v
  · exact (hl t htu).2 hf
  · exact (hl t htu).1 hf
#print axioms prefixFromTrace3269
#print axioms timeoutNoTerminal3269
end ATG.PAResearch.L3269
