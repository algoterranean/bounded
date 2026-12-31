import SearchUniqueOut3411
namespace ATG.PAResearch.Z3411
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3269
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem searchLiveUnique3411(q b n T i s e W V F:A.α)
    (S:SearchSame3404 A P q b n T i i W V)
    (hRW:RankLocal3229 A P q b W)(hRV:RankLocal3229 A P q b V)
    (hs:sShape M q b n T i W)(ht:sShape M q b n T i V)
    (hsW:sShape M q b n T (sc M i) W)(hsV:sShape M q b n T (sc M i) V)
    (hW:sLive M q b n T i s e W F)(hV:sLive M q b n T i s e V F):
    SearchSame3404 A P q b n T (sc M i) (sc M i) W V:=by
  obtain ⟨p,hp,hp',a,ha,ha',w0,hw0,w1,hw1,hread,hnext,hni,hwork,hout⟩:=hW
  obtain ⟨p',hpV,hpV',a',haV,haV',v0,hv0,v1,hv1,hreadV,hnextV,hniV,hworkV,houtV⟩:=hV
  obtain ⟨x,hx,hxb⟩:=hs.2.1
  have hpEq:p=p':=((hxb p hp).mp hp').trans ((hxb p' hpV).mp ((S.input p' hpV).mp hpV')).symm
  subst p'
  have haEq:=inputSymbolUnique3269 A P n p a a' F ha' haV'
  subst a'
  have hj0:ltP A (num M 0) (num M 2):=by rw [numTwo2965 A P];exact succ_pos A C _
  have hj1:ltP A (num M 1) (num M 2):=by rw [numTwo2965 A P,show num M 1=oneA A from zero_add A C _];exact lt_self_succ A C _
  have eq0:w0=v0:=searchReadUnique A P q b n T i _ w0 v0 V ht hj0
    (searchReadKeep3411 A P q b n T i W V _ _ S hj0 hread.1) hreadV.1
  have eq1:w1=v1:=searchReadUnique A P q b n T i _ w1 v1 V ht hj1
    (searchReadKeep3411 A P q b n T i W V _ _ S hj1 hread.2) hreadV.2
  subst v0;subst v1
  have hst:=searchNextStateUnique3411 A P q b n T i _ e W V hRW hRV hsW hsV hnext hnextV
  have hin:=searchNextInputUnique3411 A P q b n T i _ p e W V hsW hsV hni hniV
  have hw:=searchNextWorkUnique3411 A P q b n T i _ e W V S hs hsW hsV hwork hworkV
  have ho:=searchOutUnique3411 A P q b n T i _ e W V S hs.2.2.2 hsW.2.2.2 hsV.2.2.2 hout houtV
  exact ⟨hst,hin,fun j p hj hp=>(hw j p hj hp).1,fun j p hj hp=>(hw j p hj hp).2,ho.1,ho.2⟩

-- Determinism of the full historical physical search step, including
-- terminal freeze. Same horizon; different represented grid witnesses.
include P in
theorem searchStepUnique3411(q b n T i e W V F:A.α)
    (S:SearchSame3404 A P q b n T i i W V)
    (hRW:RankLocal3229 A P q b W)(hRV:RankLocal3229 A P q b V)
    (hs:sShape M q b n T i W)(ht:sShape M q b n T i V)
    (hsW:sShape M q b n T (sc M i) W)(hsV:sShape M q b n T (sc M i) V)
    (hW:sStep M q b n T i e W F)(hV:sStep M q b n T i e V F):
    SearchSame3404 A P q b n T (sc M i) (sc M i) W V:=by
  obtain ⟨s,hS,hb,hLive,hFreeze⟩:=hW
  obtain ⟨t,hT,hbt,hLive',hFreeze'⟩:=hV
  obtain ⟨x,hx,hxb⟩:=hs.1
  have he:s=t:=((hxb s hS).mp hb).trans ((hxb t hT).mp ((S.state t hT).mp hbt)).symm
  subst t
  by_cases hlt:ltP A s q
  · have hL:ltI M s q:=(strictPA3085 A P _ _).mpr hlt
    exact searchLiveUnique3411 A P q b n T i s e W V F S hRW hRV hs ht hsW hsV (hLive hL) (hLive' hL)
  · have hterm:leP A q s:=not_lt_le A C _ _ hlt
    have pairW:SearchSame3404 A P q b n T i (sc M i) W W:=
      searchSame3404 A P q b n T i (sc M i) W W
        (fun j hj=>(hFreeze hterm j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).symm)
    have pairV:SearchSame3404 A P q b n T i (sc M i) V V:=
      searchSame3404 A P q b n T i (sc M i) V V
        (fun j hj=>(hFreeze' hterm j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).symm)
    exact searchSameTrans3411 A P q b n T (sc M i) i (sc M i) W V V
      (searchSameTrans3411 A P q b n T (sc M i) i i W W V
        (searchSameSymm3411 A P q b n T i (sc M i) W W pairW) S) pairV

#print axioms searchLiveUnique3411
#print axioms searchStepUnique3411
end ATG.PAResearch.Z3411
