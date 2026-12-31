import ClockChoice3261
import Outcome3277
namespace ATG.PAResearch.L3321
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
-- Literal arbitrary represented raw time cap, NOT an exponent and no
-- premise that a standard program terminates.
def RawTerminal3321(v:Bool)(e F cap:A.α):Prop :=
  ∃q b n t Z,leP A t cap∧
    Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord v)
def RawLive3321(e F cap:A.α):Prop :=
  ∃q b n W,PrefixGood3253 A P q b n cap cap e W F∧
    ∀i,leP A i cap→LiveAt3261 A P q b n cap W i

include P in
theorem rawChoice3321(e F s:A.α)(hv:NumericValid A P e)(hn:F≠A.zero):
    RawLive3321 A P e F s∨RawTerminal3321 A P true e F s∨RawTerminal3321 A P false e F s:=by
  obtain ⟨q,b,R,hR⟩:=(validStatic3277 A P e).mp hv
  obtain ⟨n,hn⟩:=nonzeroLength3277 A P F hn
  obtain ⟨W,hW⟩:=prefixTotal3253 A P q b n s e R F hR hn
  rcases terminalChoice3261 A P q b n s e W F hW with h|⟨t,v,Z,ht,hZ,hcrop⟩
  · exact Or.inl ⟨q,b,n,W,hW,h⟩
  · cases v
    · exact Or.inr (Or.inr ⟨q,b,n,t,Z,ht,hZ⟩)
    · exact Or.inr (Or.inl ⟨q,b,n,t,Z,ht,hZ⟩)

include P in
theorem liveExcludesRaw3321(e F s:A.α)(h:RawLive3321 A P e F s)(v:Bool):
    ¬RawTerminal3321 A P v e F s:=by
  obtain ⟨q,b,n,W,hW,hl⟩:=h
  rintro ⟨q',b',n',t,V,ht,hrec⟩
  obtain ⟨hvalid,⟨_,hlive⟩,hflag⟩:=(firstRecordExact3229 A P q' b' n' t e V F v).mp hrec
  have hV:=prefixFromTrace3269 A P q' b' n' t e V F hvalid
  obtain ⟨hq,hb⟩:=headerWidthUnique3229 A P q b q' b' e W V hW.static hV.static
  have hnn:n=n':=(C).inj _ _ (hW.lenF.symm.trans hV.lenF)
  subst q';subst b';subst n'
  have hsame:=traceUnique3269 A P q b n s t e W V F ht hW hV hlive t (le_refl A C _)
  have hstate:leP A (if v then q else sc M q) (sc M q):=by
    cases v
    · exact le_refl A C _
    · rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  have hf:=(hsame.state _ hstate).mpr hflag
  cases v
  · exact (hl t ht).2 hf
  · exact (hl t ht).1 hf

include P in
theorem rawTerminalUnique3321(e F s S:A.α)(v w:Bool)
    (hv:RawTerminal3321 A P v e F s)(hw:RawTerminal3321 A P w e F S):v=w:=by
  obtain ⟨q,b,n,t,Z,_,hr⟩:=hv
  obtain ⟨q',b',n',t',W,_,hr'⟩:=hw
  have hZ:=prefixFromTrace3269 A P q b n t e Z F ((firstRecordExact3229 A P q b n t e Z F v).mp hr).1
  have hW:=prefixFromTrace3269 A P q' b' n' t' e W F ((firstRecordExact3229 A P q' b' n' t' e W F w).mp hr').1
  obtain ⟨hq,hb⟩:=headerWidthUnique3229 A P q b q' b' e Z W hZ.static hW.static
  have hnn:n=n':=(C).inj _ _ (hZ.lenF.symm.trans hW.lenF)
  subst q';subst b';subst n'
  rcases le_total A C t t' with ht|ht
  · exact (orderedTerminal3269 A P q b n t' t e W Z F w v ht hr' hr).2.symm
  · exact (orderedTerminal3269 A P q b n t t' e Z W F v w ht hr hr').2

include P in
theorem rawOrdinaryClock3321(e F n d T:A.α)(v:Bool)
    (hn:(M).length F=A.succ n)(hp:PowGraph A P (A.add n (twoA A)) d T):
    RawTerminal3321 A P v e F T↔NumericTerminal A P v e F d:=by
  constructor
  · rintro ⟨q,b,n',t,Z,ht,hr⟩
    have hW:=prefixFromTrace3269 A P q b n' t e Z F ((firstRecordExact3229 A P q b n' t e Z F v).mp hr).1
    have he:n'=n:=(C).inj _ _ (hW.lenF.symm.trans hn)
    subst n'
    exact clippedClock3261 A P q b n t T e Z F d v hr hp ht
  · intro h
    obtain ⟨q,b,n',t,Z,T',hr,hp',hle⟩:=powerFirst3277 A P v e F d h
    have hW:=prefixFromTrace3269 A P q b n' t e Z F ((firstRecordExact3229 A P q b n' t e Z F v).mp hr).1
    have he:n'=n:=(C).inj _ _ (hW.lenF.symm.trans hn)
    subst n'
    obtain ⟨x,hx,hu⟩:=pow_graph_total_unique A P (A.add n (twoA A)) d
    have h:T'=T:=(hu T' hp').trans (hu T hp).symm
    subst T'
    exact ⟨q,b,n,t,Z,hle,hr⟩

include P in
theorem rawCapMono3321(e F s S:A.α)(v:Bool)(h:RawTerminal3321 A P v e F s)(hs:leP A s S):
    RawTerminal3321 A P v e F S:=by
  obtain ⟨q,b,n,t,Z,ht,hr⟩:=h
  exact ⟨q,b,n,t,Z,le_trans A C _ _ _ ht hs,hr⟩
#print axioms rawChoice3321
#print axioms liveExcludesRaw3321
#print axioms rawTerminalUnique3321
#print axioms rawOrdinaryClock3321
#print axioms rawCapMono3321
end ATG.PAResearch.L3321
