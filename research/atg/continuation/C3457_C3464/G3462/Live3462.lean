import RankUnique3462
namespace G3462
open G3446 ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open ATG.PAResearch.NativeDynamic2957
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar
noncomputable section
set_option maxHeartbeats 3000000

theorem workUnique (M:Model)(H:OrderFacts M)(A:MoveArith M)(q b n T Z i r:M.Num)(e W V:M.Str)
    (h:RowEqual M q b n T Z i W V)
    (hz:M.le Z T)
    (hs:shapeI2997 M q b n T i W)
    (hsW:shapeI2997 M q b n T (sc M i) W)
    (hsV:shapeI2997 M q b n Z (sc M i) V)
    (hw:workI M q b n T i r e W)(hv:workI M q b n Z i r e V):
    ∀j p,ltI M j (num M 5)→M.le p Z→
    (M.bit (headAtI M q b n T (sc M i) j p) W↔M.bit (headAtI M q b n Z (sc M i) j p) V)∧
    ((M.bit (cellAtI M q b n T (sc M i) j p) W↔M.bit (cellAtI M q b n Z (sc M i) j p) V)∧
     (M.bit (sc M (cellAtI M q b n T (sc M i) j p)) W↔M.bit (sc M (cellAtI M q b n Z (sc M i) j p)) V)):=by
  intro j p hj hp
  obtain ⟨old,ho,ho',new,hn,hn',wr,hwr,hwr',mv,hmv,hmv',hm,hu⟩:=hw j hj.1 hj
  obtain ⟨old',hoV,hoV',new',hnV,hnV',wr',hwrV,hwrV',mv',hmvV,hmvV',hmV,huV⟩:=hv j hj.1 hj
  obtain ⟨s,_,_,hhead⟩:=(hs.2.2 j hj.1 hj).1
  have eq:old=old':=((hhead old ho).mp ho').trans ((hhead old' (H.trans _ _ _ hoV hz)).mp ((h.head j old' hj hoV).mpr hoV')).symm
  subst old'
  have eqw:wr=wr':=pairUnique M e _ wr wr' hwr' hwrV'
  have eqm:mv=mv':=pairUnique M e _ mv mv' hmv' hmvV'
  subst wr';subst mv'
  have eqn:new=new':=moveUnique M A old new new' mv hm hmV
  subst new'
  constructor
  · obtain ⟨s,_,_,sh⟩:=(hsW.2.2 j hj.1 hj).1
    obtain ⟨t,_,_,th⟩:=(hsV.2.2 j hj.1 hj).1
    have eq:s=t:=((sh new hn).mp hn').symm.trans ((th new hnV).mp hnV')
    subst t
    exact (sh p (H.trans _ _ _ hp hz)).trans (th p hp).symm
  · by_cases he:p=old
    · exact pairBits M A W V _ _ wr ((hu p (H.trans _ _ _ hp hz)).1 he) ((huV p hp).1 he)
    · obtain ⟨a,b'⟩:=(hu p (H.trans _ _ _ hp hz)).2 he
      obtain ⟨a',b''⟩:=(huV p hp).2 he
      obtain ⟨c,d⟩:=h.cell j p hj hp
      exact ⟨a.symm.trans (c.trans a'),b'.symm.trans (d.trans b'')⟩

variable {P:Structure}{M:Model}(B:Bridge P M)(C:SharpContext B)
include C in
theorem liveUnique (q b n T Z i s:M.Num)(e W V F:M.Str)
    (h:RowEqual M q b n T Z i W V)(hi:M.le i Z)(hz:M.le Z T)
    (hs:shapeI2997 M q b n T i W)
    (hsW:shapeI2997 M q b n T (sc M i) W)
    (hsV:shapeI2997 M q b n Z (sc M i) V)
    (hRank:Eval M (rankEnvM M q b) (fun _=>W) rankFormula)
    (hRank':Eval M (rankEnvM M q b) (fun _=>V) rankFormula)
    (hl:liveI M q b n T i s e W F)(hl':liveI M q b n Z i s e V F):
    RowEqual M q b n T Z (sc M i) W V:=by
  obtain ⟨p,hp,hp',a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hl
  obtain ⟨p',hpV,hpV',a',haV,haV',v0,hv0,v1,hv1,v2,hv2,v3,hv3,v4,hv4,hreadV,hnextV,hniV,hworkV⟩:=hl'
  obtain ⟨x,hx,hxb⟩:=hs.2.1
  have hpEq:p=p':=((hxb p hp).mp hp').trans ((hxb p' hpV).mp ((h.input p' hpV).mpr hpV')).symm
  subst p'
  have haEq:=inputSymbolUnique M C.moveArith n p a a' F ha' haV'
  subst a'
  rcases hread with ⟨r0,r1,r2,r3,r4⟩
  rcases hreadV with ⟨r0',r1',r2',r3',r4'⟩
  have h0:=readCopies M C.order q b n T Z i _ w0 v0 W V h hs hi hz C.moveArith.tape0 r0 r0'
  have h1:=readCopies M C.order q b n T Z i _ w1 v1 W V h hs hi hz C.moveArith.tape1 r1 r1'
  have h2:=readCopies M C.order q b n T Z i _ w2 v2 W V h hs hi hz C.moveArith.tape2 r2 r2'
  have h3:=readCopies M C.order q b n T Z i _ w3 v3 W V h hs hi hz C.moveArith.tape3 r3 r3'
  have h4:=readCopies M C.order q b n T Z i _ w4 v4 W V h hs hi hz C.moveArith.tape4 r4 r4'
  subst v0;subst v1;subst v2;subst v3;subst v4
  let r:=scanRowI M s a w0 w1 w2 w3 w4
  obtain ⟨sW,hSW,hSB,hDW⟩:=hnext
  obtain ⟨sV,hSV,hSBV,hDV⟩:=hnextV
  have he:=sameDest B C q b n T Z i r sW sV e W V hRank hRank' hSW hSV hDW hDV
  obtain ⟨act,hAct,hAB,new,hNew,hNb,hMove⟩:=hni
  obtain ⟨act',hActV,hABV,new',hNewV,hNbV,hMoveV⟩:=hniV
  have eqact:=pairUnique M e _ act act' hAB hABV
  subst act'
  have eqnew:=inputMoveUnique M C.moveArith p new new' act (sc M n) hMove hMoveV
  have hwork':=workUnique M C.order C.moveArith q b n T Z i r e W V h hz hs hsW hsV hwork hworkV
  exact ⟨shapeHot M _ _ _ _ _ hSW hSV hsW.1 hsV.1 hSB hSBV he,
    shapeHot M _ _ _ _ _ hNew hNewV hsW.2.1 hsV.2.1 hNb hNbV eqnew,
    fun j p hj hp=>(hwork' j p hj hp).1,fun j p hj hp=>(hwork' j p hj hp).2⟩

#print axioms workUnique
#print axioms liveUnique
end
end G3462
