import WorkUnique3269
namespace ATG.PAResearch.L3269
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem liveUnique3269(q b n T Z i s e W V F:A.α)
    (h:RowEqual3269 A P q b n T Z i W V)(hi:ltP A i Z)(hz:leP A Z T)(hsl:ltP A s q)
    (hW:PrefixGood3253 A P q b n T T e W F)(hV:PrefixGood3253 A P q b n Z Z e V F)
    (hl:liveI M q b n T i s e W F)(hl':liveI M q b n Z i s e V F):
    RowEqual3269 A P q b n T Z (sc M i) W V:=by
  have hiZ:=lt_le A _ _ hi
  have hnZ:leP A (sc M i) Z:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hi
  have hs:=hW.shape i (le_trans A C _ _ _ hiZ hz)
  have ht:=hV.shape i hiZ
  have hsW:=hW.shape (sc M i) (le_trans A C _ _ _ hnZ hz)
  have hsV:=hV.shape (sc M i) hnZ
  obtain ⟨p,hp,hp',a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hl
  obtain ⟨p',hpV,hpV',a',haV,haV',v0,hv0,v1,hv1,v2,hv2,v3,hv3,v4,hv4,hreadV,hnextV,hniV,hworkV⟩:=hl'
  obtain ⟨x,hx,hxb⟩:=hs.2.1
  have hpEq:p=p':=((hxb p hp).mp hp').trans ((hxb p' hpV).mp ((h.input p' hpV).mpr hpV')).symm
  subst p'
  have haEq:=inputSymbolUnique3269 A P n p a a' F ha' haV'
  subst a'
  have jBound(k:Nat)(hk:k<5):ltP A (num M k) (num M 5):=by
    rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  rcases hread with ⟨r0,r1,r2,r3,r4⟩
  rcases hreadV with ⟨r0',r1',r2',r3',r4'⟩
  have h0:=readCopies3269 A P q b n T Z i _ w0 v0 W V h hs hiZ hz (jBound 0 (by decide)) r0 r0'
  have h1:=readCopies3269 A P q b n T Z i _ w1 v1 W V h hs hiZ hz (jBound 1 (by decide)) r1 r1'
  have h2:=readCopies3269 A P q b n T Z i _ w2 v2 W V h hs hiZ hz (jBound 2 (by decide)) r2 r2'
  have h3:=readCopies3269 A P q b n T Z i _ w3 v3 W V h hs hiZ hz (jBound 3 (by decide)) r3 r3'
  have h4:=readCopies3269 A P q b n T Z i _ w4 v4 W V h hs hiZ hz (jBound 4 (by decide)) r4 r4'
  subst v0;subst v1;subst v2;subst v3;subst v4
  let r:=scanRowI M s a w0 w1 w2 w3 w4
  have hr:=scanBound3237 A P s q a w0 w1 w2 w3 w4 hsl ha hw0 hw1 hw2 hw3 hw4
  obtain ⟨sW,hSW,hSB,hRank⟩:=hnext
  obtain ⟨sV,hSV,hSBV,hRankV⟩:=hnextV
  have dW:destRel3229 A P q b e W r sW:=⟨by rw [←scEq3005 A P];exact hSW,
    fun j hj=>hRank j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  have dV:destRel3229 A P q b e V r sV:=⟨by rw [←scEq3005 A P];exact hSV,
    fun j hj=>hRankV j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  have he:=codeDestCopies3237 A P q b e W V r sW sV hW.static hV.static hr dW dV
  obtain ⟨act,hAct,hAB,new,hNew,hNb,hMove⟩:=hni
  obtain ⟨act',hActV,hABV,new',hNewV,hNbV,hMoveV⟩:=hniV
  have eqact:=pairUnique3229 A P e _ act act' hAB hABV
  subst act'
  have eqnew:=inputMoveUnique3269 A P p new new' act (sc M n) hMove hMoveV
  have hwork':=workUnique3269 A P q b n T Z i r e W V h hi hz hs hsW hsV hwork hworkV
  refine ⟨shapeHot3269 A P _ _ _ _ _ hSW hSV hsW.1 hsV.1 hSB hSBV he,
    shapeHot3269 A P _ _ _ _ _ hNew hNewV hsW.2.1 hsV.2.1 hNb hNbV eqnew,
    fun j p hj hp=>(hwork' j p hj hp).1,fun j p hj hp=>(hwork' j p hj hp).2⟩
#print axioms liveUnique3269
end ATG.PAResearch.L3269
