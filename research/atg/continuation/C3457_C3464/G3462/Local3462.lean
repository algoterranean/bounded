import Header3462
import Shape2997
import Initial3029
namespace G3462
open G3446 ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open ATG.PAResearch.NativeDynamic2957
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Elementary arithmetic facts for the physical tape actions. They hold
in textbook bounded arithmetic; no execution/computation axiom. -/
structure MoveArith (M:Model):Prop where
  d01 : M.zero≠M.one
  d02 : M.zero≠num M 2
  d12 : M.one≠num M 2
  inj : ∀x y,sc M x=sc M y→x=y
  succnz : ∀x,sc M x≠M.zero
  tape0 : ltI M (num M 0) (num M 5)
  tape1 : ltI M (num M 1) (num M 5)
  tape2 : ltI M (num M 2) (num M 5)
  tape3 : ltI M (num M 3) (num M 5)
  tape4 : ltI M (num M 4) (num M 5)

theorem pairUnique (M:Model)(W:M.Str)(p a b:M.Num)
    (ha:pairAtI M W p a)(hb:pairAtI M W p b):a=b:=by
  rcases ha with ⟨ha,h0,h1⟩|⟨ha,h0,h1⟩|⟨ha,h0,h1⟩ <;>
    rcases hb with ⟨hb,h0',h1'⟩|⟨hb,h0',h1'⟩|⟨hb,h0',h1'⟩ <;>
      first | exact ha.trans hb.symm | exact False.elim (h0 h0') | exact False.elim (h0' h0) | exact False.elim (h1 h1') | exact False.elim (h1' h1)

theorem pairBits (M:Model)(A:MoveArith M)(W V:M.Str)(p q a:M.Num)
    (h:pairAtI M W p a)(h':pairAtI M V q a):
    (M.bit p W↔M.bit q V)∧(M.bit (sc M p) W↔M.bit (sc M q) V):=by
  rcases h with ⟨ha,h0,h1⟩|⟨ha,h0,h1⟩|⟨ha,h0,h1⟩ <;>
    rcases h' with ⟨hb,h0',h1'⟩|⟨hb,h0',h1'⟩|⟨hb,h0',h1'⟩
  all_goals first
    | exact ⟨by tauto,by tauto⟩
    | exact False.elim (A.d01 (ha.symm.trans hb))
    | exact False.elim (A.d01 (hb.symm.trans ha))
    | exact False.elim (A.d02 (ha.symm.trans hb))
    | exact False.elim (A.d02 (hb.symm.trans ha))
    | exact False.elim (A.d12 (ha.symm.trans hb))
    | exact False.elim (A.d12 (hb.symm.trans ha))

theorem pairTransport (M:Model)(W V:M.Str)(p q a:M.Num)
    (h0:M.bit p W↔M.bit q V)(h1:M.bit (sc M p) W↔M.bit (sc M q) V):
    pairAtI M W p a↔pairAtI M V q a:=by
  unfold pairAtI
  rw [h0,h1]

theorem moveUnique (M:Model)(A:MoveArith M)(old x y a:M.Num)
    (hx:moveI M old x a)(hy:moveI M old y a):x=y:=by
  have h01:=A.d01;have h02:=A.d02;have h12:=A.d12
  unfold moveI at hx hy
  rcases hx with ⟨ha,hx|hx⟩|⟨ha,hx⟩|⟨ha,hx⟩ <;>
    rcases hy with ⟨hb,hy|hy⟩|⟨hb,hy⟩|⟨hb,hy⟩ <;>
    try {exfalso; first | exact h01 (ha.symm.trans hb) | exact h01 (hb.symm.trans ha) | exact h02 (ha.symm.trans hb) | exact h02 (hb.symm.trans ha) | exact h12 (ha.symm.trans hb) | exact h12 (hb.symm.trans ha)}
  · exact hx.2.trans hy.2.symm
  · exact False.elim (A.succnz y (hy.symm.trans hx.1))
  · exact False.elim (A.succnz x (hx.symm.trans hy.1))
  · exact A.inj _ _ (hx.symm.trans hy)
  · exact hx.symm.trans hy
  · exact hx.trans hy.symm

theorem inputMoveUnique (M:Model)(A:MoveArith M)(old x y a n:M.Num)
    (hx:inputMoveI M old x a n)(hy:inputMoveI M old y a n):x=y:=by
  have h01:=A.d01;have h02:=A.d02;have h12:=A.d12
  unfold inputMoveI at hx hy
  rcases hx with ⟨ha,hx|hx⟩|⟨ha,hx⟩|⟨ha,hx|hx⟩ <;>
    rcases hy with ⟨hb,hy|hy⟩|⟨hb,hy⟩|⟨hb,hy|hy⟩ <;>
    try {exfalso; first | exact h01 (ha.symm.trans hb) | exact h01 (hb.symm.trans ha) | exact h02 (ha.symm.trans hb) | exact h02 (hb.symm.trans ha) | exact h12 (ha.symm.trans hb) | exact h12 (hb.symm.trans ha)}
  · exact hx.2.trans hy.2.symm
  · exact False.elim (A.succnz y (hy.symm.trans hx.1))
  · exact False.elim (A.succnz x (hx.symm.trans hy.1))
  · exact A.inj _ _ (hx.symm.trans hy)
  · exact hx.symm.trans hy
  · exact hx.2.trans hy.2.symm
  · exact False.elim (hy.1.2 hx.1)
  · exact False.elim (hx.1.2 hy.1)
  · exact hx.2.trans hy.2.symm

theorem inputSymbolUnique (M:Model)(A:MoveArith M)(n h x y:M.Num)(F:M.Str)
    (hx:inputSymbolI M n h x F)(hy:inputSymbolI M n h y F):x=y:=by
  unfold inputSymbolI at hx hy
  rcases hx with ⟨h0,hx⟩|⟨hN,hx⟩|⟨j,hjn,hjlt,hj,hx|hx⟩ <;>
    rcases hy with ⟨h0',hy⟩|⟨hN',hy⟩|⟨k,hkn,hklt,hk,hy|hy⟩ <;>
    try {exact (by first | exact hx.trans hy.symm | exact hx.2.trans hy.2.symm)}
  all_goals try {exfalso; first
    | exact A.succnz n (hN.symm.trans h0')
    | exact A.succnz n (hN'.symm.trans h0)
    | exact A.succnz j (hj.symm.trans h0')
    | exact A.succnz k (hk.symm.trans h0)
    | exact hjlt.2 (A.inj _ _ (hj.symm.trans hN'))
    | exact hklt.2 (A.inj _ _ (hk.symm.trans hN))
    | have he:j=k:=A.inj _ _ (hj.symm.trans hk); subst k;exact hx.1 hy.1
    | have he:j=k:=A.inj _ _ (hj.symm.trans hk); subst k;exact hy.1 hx.1}

structure RowEqual (M:Model)(q b n T Z i:M.Num)(W V:M.Str):Prop where
  state:∀s,M.le s (sc M q)→
    (M.bit (stateAtI M q b n T i s) W↔M.bit (stateAtI M q b n Z i s) V)
  input:∀s,M.le s (sc M n)→
    (M.bit (inputAtI M q b n T i s) W↔M.bit (inputAtI M q b n Z i s) V)
  head:∀j p,ltI M j (num M 5)→M.le p Z→
    (M.bit (headAtI M q b n T i j p) W↔M.bit (headAtI M q b n Z i j p) V)
  cell:∀j p,ltI M j (num M 5)→M.le p Z→
    ((M.bit (cellAtI M q b n T i j p) W↔M.bit (cellAtI M q b n Z i j p) V)∧
    (M.bit (sc M (cellAtI M q b n T i j p)) W↔M.bit (sc M (cellAtI M q b n Z i j p)) V))

theorem shapeHot (M:Model)(B s t:M.Num)(f g:M.Num→Prop)
    (hs:M.le s B)(ht:M.le t B)
    (hf:∃x,M.le x B∧∀j,M.le j B→(f j↔j=x))
    (hg:∃x,M.le x B∧∀j,M.le j B→(g j↔j=x))
    (hfs:f s)(hgt:g t)(he:s=t):∀j,M.le j B→(f j↔g j):=by
  obtain ⟨x,_,hx'⟩:=hf
  obtain ⟨y,_,hy'⟩:=hg
  have ex:s=x:=(hx' s hs).mp hfs
  have ey:t=y:=(hy' t ht).mp hgt
  subst x;subst y;subst t
  exact fun j hj=>(hx' j hj).trans (hy' j hj).symm

theorem rowZero (M:Model)(H:OrderFacts M)(A:MoveArith M)(q b n T Z:M.Num)(W V:M.Str)
    (hz:M.le Z T)
    (hs:shapeI2997 M q b n T M.zero W)(hs':shapeI2997 M q b n Z M.zero V)
    (h0:initialI3029 M q b n T W)(h0':initialI3029 M q b n Z V):
    RowEqual M q b n T Z M.zero W V:=by
  refine ⟨shapeHot M _ _ _ _ _ (H.zero _) (H.zero _) hs.1 hs'.1 h0.1 h0'.1 rfl,
    shapeHot M _ _ _ _ _ (H.zero _) (H.zero _) hs.2.1 hs'.2.1 h0.2.1 h0'.2.1 rfl,?_,?_⟩
  · intro j p hj hp
    obtain ⟨s,_,_,hst⟩:=(hs.2.2 j hj.1 hj).1
    obtain ⟨s',_,_,hsz⟩:=(hs'.2.2 j hj.1 hj).1
    have eq:M.zero=s:=(hst _ (H.zero _)).mp (h0.2.2 j hj.1 hj).1
    have eq':M.zero=s':=(hsz _ (H.zero _)).mp (h0'.2.2 j hj.1 hj).1
    rw [←eq] at hst
    rw [←eq'] at hsz
    exact (hst p (H.trans _ _ _ hp hz)).trans (hsz p hp).symm
  · intro j p hj hp
    exact pairBits M A W V _ _ M.zero
      ((h0.2.2 j hj.1 hj).2 p (H.trans _ _ _ hp hz))
      ((h0'.2.2 j hj.1 hj).2 p hp)

theorem readCopies (M:Model)(H:OrderFacts M)(q b n T Z i j x y:M.Num)(W V:M.Str)
    (h:RowEqual M q b n T Z i W V)(hs:shapeI2997 M q b n T i W)
    (hi:M.le i Z)(hz:M.le Z T)(hj:ltI M j (num M 5))
    (hx:readI M q b n T i j x W)(hy:readI M q b n Z i j y V):x=y:=by
  obtain ⟨p,hp,hp',hx⟩:=hx
  obtain ⟨p',hq,hq',hy⟩:=hy
  obtain ⟨s,hsi,_,hh⟩:=(hs.2.2 j hj.1 hj).1
  have eq:p=s:=(hh p hp).mp hp'
  have eq':p'=s:=(hh p' (H.trans _ _ _ hq hz)).mp ((h.head j p' hj hq).mpr hq')
  have hpz:M.le p Z:=H.trans _ _ _ (eq.symm ▸ hsi) hi
  have hpq:p=p':=eq.trans eq'.symm
  rw [←hpq] at hy
  obtain ⟨h0,h1⟩:=h.cell j p hj hpz
  exact pairUnique M V _ x y ((pairTransport M W V _ _ x h0 h1).mp hx) hy

#print axioms pairUnique
#print axioms pairBits
#print axioms pairTransport
#print axioms moveUnique
#print axioms inputMoveUnique
#print axioms inputSymbolUnique
#print axioms shapeHot
#print axioms rowZero
#print axioms readCopies
end
end G3462
