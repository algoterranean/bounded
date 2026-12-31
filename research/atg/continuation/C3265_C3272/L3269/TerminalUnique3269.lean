import TimeoutExact3269
namespace ATG.PAResearch.L3269
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem orderedTerminal3269(q b n T Z e W V F:A.α)(a v:Bool)
    (hz:leP A Z T)
    (hW:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (firstRecord a))
    (hV:Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (firstRecord v)):
    Z=T∧a=v:=by
  obtain ⟨hWT,⟨_,hlW⟩,hfW⟩:=(firstRecordExact3229 A P q b n T e W F a).mp hW
  obtain ⟨hVT,⟨_,hlV⟩,hfV⟩:=(firstRecordExact3229 A P q b n Z e V F v).mp hV
  have hWP:=prefixFromTrace3269 A P q b n T e W F hWT
  have hVP:=prefixFromTrace3269 A P q b n Z e V F hVT
  have hs:=traceUnique3269 A P q b n T Z e W V F hz hWP hVP hlV Z (le_refl A C _)
  have hq:leP A q (sc M q):=by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  have hv:leP A (if v then q else sc M q) (sc M q):=by cases v;exact le_refl A C _;exact hq
  have hw:=(hs.state _ hv).mpr hfV
  have he:Z=T:=by
    rcases (le_lt_or_eq A C _ _).mp hz with hlt|he
    · exact False.elim (by cases v;exact (hlW Z hlt).2 hw;exact (hlW Z hlt).1 hw)
    · exact he
  subst Z
  refine ⟨rfl,?_⟩
  obtain ⟨s,_,hb⟩:=(hWP.shape T (le_refl A C _)).1
  have ha:leP A (if a then q else sc M q) (sc M q):=by cases a;exact le_refl A C _;exact hq
  have eq:=((hb _ ha).mp hfW).trans ((hb _ hv).mp hw).symm
  cases a <;> cases v <;> try rfl
  · exact False.elim (((strictPA3085 A P _ _).mpr (lt_self_succ A C q)).2 (by rw [←scEq3005 A P];exact eq.symm))
  · exact False.elim (((strictPA3085 A P _ _).mpr (lt_self_succ A C q)).2 (by rw [←scEq3005 A P];exact eq))
#print axioms orderedTerminal3269
end ATG.PAResearch.L3269
