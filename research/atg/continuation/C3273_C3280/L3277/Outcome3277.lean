import TerminalUnique3269
namespace ATG.PAResearch.L3277
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem validStatic3277(e:A.α):NumericValid A P e↔∃q b R,Static3229 A P q b e R:=by
  unfold NumericValid Static3229
  simp only [staticCheck_exact A P]

include P in
theorem nonzeroLength3277(F:A.α)(h:F≠A.zero):∃n,(M).length F=A.succ n:=by
  obtain ⟨n,hn,_⟩:=(actual_marked_nonzero A P F).mpr h
  rw [actual_suc A P] at hn
  exact ⟨n,hn⟩

include P in
theorem powerFirst3277(v:Bool)(e F d:A.α)(h:NumericTerminal A P v e F d):
    ∃q b n t Z T,
      Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord v)∧
      PowGraph A P (A.add n (twoA A)) d T∧leP A t T:=by
  obtain ⟨t,q,b,n,Z,ht,T,hT,hu⟩:=(actual_terminal_iff_power A P v e F d).mp
    ((numeric_terminal_exact A P v e F d).mp h)
  refine ⟨q,b,n,t,Z,T,?_,hT,hu⟩
  apply (formula_local _ (firstRecord_scoped v) _ _).mp ht
  all_goals intro j hj <;> interval_cases j <;> rfl

include P in
theorem verdictUnique3277(e F d d':A.α)(v w:Bool)
    (hv:NumericTerminal A P v e F d)(hw:NumericTerminal A P w e F d'):v=w:=by
  obtain ⟨q,b,n,t,Z,T,hv',_,_⟩:=powerFirst3277 A P v e F d hv
  obtain ⟨q',b',n',t',Z',T',hw',_,_⟩:=powerFirst3277 A P w e F d' hw
  have hV:=prefixFromTrace3269 A P q b n t e Z F ((firstRecordExact3229 A P q b n t e Z F v).mp hv').1
  have hW:=prefixFromTrace3269 A P q' b' n' t' e Z' F ((firstRecordExact3229 A P q' b' n' t' e Z' F w).mp hw').1
  obtain ⟨hq,hb⟩:=headerWidthUnique3229 A P q b q' b' e Z Z' hV.static hW.static
  have hn:n=n':=(C).inj _ _ (hV.lenF.symm.trans hW.lenF)
  subst q';subst b';subst n'
  rcases le_total A C t t' with ht|ht
  · exact (orderedTerminal3269 A P q b n t' t e Z' Z F w v ht hw' hv').2.symm
  · exact (orderedTerminal3269 A P q b n t t' e Z Z' F v w ht hv' hw').2

def PhysicalTimeout3277(e F d:A.α):Prop:=
  ∃q b n T W,PowGraph A P (A.add n (twoA A)) d T∧
    PrefixGood3253 A P q b n T T e W F∧∀i,leP A i T→LiveAt3261 A P q b n T W i

def PhysicalOutcome3277(e F d o:A.α):Prop:=
  (o=A.zero∧PhysicalTimeout3277 A P e F d)∨
  (o=oneA A∧NumericTerminal A P false e F d)∨
  (o=twoA A∧NumericTerminal A P true e F d)

include P in
theorem timeoutImplies3277(e F d:A.α)(h:PhysicalTimeout3277 A P e F d):
    ∀v,¬NumericTerminal A P v e F d:=by
  obtain ⟨q,b,n,T,W,hT,hW,hl⟩:=h
  exact fun v=>timeoutNoTerminal3269 A P q b n T e W F d hW hT hl v

include P in
theorem physicalTotal3277(e F d:A.α)(he:NumericValid A P e)(hF:F≠A.zero):
    ∃o,PhysicalOutcome3277 A P e F d o:=by
  obtain ⟨q,b,R,hR⟩:=(validStatic3277 A P e).mp he
  obtain ⟨n,hn⟩:=nonzeroLength3277 A P F hF
  obtain ⟨T,W,hT,hW,hchoice⟩:=actualClockChoice3261 A P q b n e R F d hR hn
  rcases hchoice with ht|⟨t,v,Z,ht,_,_,hterm⟩
  · exact ⟨A.zero,Or.inl ⟨rfl,q,b,n,T,W,hT,hW,ht⟩⟩
  · cases v
    · exact ⟨oneA A,Or.inr (Or.inl ⟨rfl,hterm⟩)⟩
    · exact ⟨twoA A,Or.inr (Or.inr ⟨rfl,hterm⟩)⟩

include P in
theorem physicalTimeoutExact3277(e F d:A.α)(he:NumericValid A P e)(hF:F≠A.zero):
    PhysicalTimeout3277 A P e F d↔
      (¬NumericTerminal A P false e F d∧¬NumericTerminal A P true e F d):=by
  constructor
  · intro h; exact ⟨timeoutImplies3277 A P e F d h false,timeoutImplies3277 A P e F d h true⟩
  · intro h
    obtain ⟨o,ho⟩:=physicalTotal3277 A P e F d he hF
    rcases ho with ⟨_,ht⟩|⟨_,hf⟩|⟨_,hy⟩
    · exact ht
    · exact False.elim (h.1 hf)
    · exact False.elim (h.2 hy)

#print axioms validStatic3277
#print axioms nonzeroLength3277
#print axioms powerFirst3277
#print axioms verdictUnique3277
#print axioms timeoutImplies3277
#print axioms physicalTotal3277
#print axioms physicalTimeoutExact3277
end ATG.PAResearch.L3277
