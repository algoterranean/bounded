import SearchReadKeep3411
namespace ATG.PAResearch.Z3411
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem searchLiveKeep3411(q b n T i s e W V F:A.α)
    (S:SearchSame3404 A P q b n T i i W V)
    (S':SearchSame3404 A P q b n T (sc M i) (sc M i) W V)
    (hRank:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W))
    (h:sLive M q b n T i s e W F):sLive M q b n T i s e V F:=by
  obtain ⟨ip,hip,hIp,a,ha,hInput,w0,hw0,w1,hw1,hread,hn,hi,hwk,ho⟩:=h
  refine ⟨ip,hip,(S.input ip hip).mpr hIp,a,ha,hInput,w0,hw0,w1,hw1,?_,?_,?_,?_,?_⟩
  · have hj0:ltP A (num M 0) (num M 2):=by rw [numTwo2965 A P];exact succ_pos A C _
    have hj1:ltP A (num M 1) (num M 2):=by rw [numTwo2965 A P,show num M 1=oneA A from zero_add A C _];exact lt_self_succ A C _
    exact ⟨searchReadKeep3411 A P q b n T i W V _ _ S hj0 hread.1,
      searchReadKeep3411 A P q b n T i W V _ _ S hj1 hread.2⟩
  · exact searchNextStateKeep3411 A P q b n T i _ e W V S' hRank hn
  · exact searchNextInputKeep3411 A P q b n T i _ ip e W V S' hi
  · exact searchNextWorkKeep3411 A P q b n T i _ e W V S S' hwk
  · exact searchNextOutKeep3411 A P q b n T i _ e W V S S' ho

-- Full historical actual step is preserved for any old row pair that
-- does not touch the patched row. Both live and terminal cases.
include P in
theorem searchStepKeep3411(q b n T target W V e F i:A.α)
    (K:SearchKeep3404 A P q b n T target W V)(hi:ltP A i T)
    (hne:i≠target)(hne':A.succ i≠target)(h:sStep M q b n T i e W F):
    sStep M q b n T i e V F:=by
  have hb:leP A i T:=lt_le A _ _ hi
  have hb':leP A (A.succ i) T:=(succ_le_lt A C _ _).mpr hi
  have S:=searchKeepRow3411 A P q b n T target W V i K hb hne
  have S':SearchSame3404 A P q b n T (sc M i) (sc M i) W V:=by
    rw [scEq3005 A P]
    exact searchKeepRow3411 A P q b n T target W V (A.succ i) K hb' hne'
  obtain ⟨s,hs,hbit,hLive,hFreeze⟩:=h
  refine ⟨s,hs,(S.state s hs).mpr hbit,?_,?_⟩
  · intro hlt
    exact searchLiveKeep3411 A P q b n T i s e W V F S S' K.rank (hLive hlt)
  · intro hterm j hj hj'
    have ho:ltP A j (sRowSize M q n T):=(strictPA3085 A P _ _).mp hj'
    have hh:=hFreeze hterm j hj hj'
    rw [scEq3005 A P] at hh ⊢
    exact (K.row i j hb hne ho).trans (hh.trans ((K.row (A.succ i) j hb' hne' ho).symm))

#print axioms searchLiveKeep3411
#print axioms searchStepKeep3411
end ATG.PAResearch.Z3411
