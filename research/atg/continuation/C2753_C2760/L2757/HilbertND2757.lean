import BoundLiteral2749
namespace ATG.PAResearch.L2757
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2669 ATG.PAResearch.L2709 ATG.PAResearch.L2733 ATG.PAResearch.L2741
set_option maxHeartbeats 3000000

-- Actual derivations encoded as a single context implication.
def DProof (g f:DFormula):Prop:=Nonempty (HilbertPA (.imp g f))
def topD:DFormula:=.eq .zero .zero
def botD:DFormula:=.neg topD

theorem hlBotNeg {Γ:List DFormula}:Nonempty (HLocal Γ (.neg botD)):=by
  obtain ⟨d⟩:=hilbert_dni topD
  exact ⟨.closed (.mp d (.refl _))⟩

theorem hlNotIntro {Γ:List DFormula}{f:DFormula}(h:HLocal (f::Γ) botD):Nonempty (HLocal Γ (.neg f)):=by
  obtain ⟨p⟩:=discharge h
  obtain ⟨contra⟩:=contraposition_formula f botD
  obtain ⟨nb⟩:=hlBotNeg (Γ:=Γ)
  exact ⟨.mp (.mp (.closed contra) p) nb⟩
theorem hlByContra {Γ:List DFormula}{f:DFormula}(h:HLocal ((.neg f)::Γ) botD):Nonempty (HLocal Γ f):=by
  obtain ⟨p⟩:=hlNotIntro h
  obtain ⟨d⟩:=hilbert_dn f
  exact ⟨.mp (.closed d) p⟩
theorem hlFalse {Γ:List DFormula}{f:DFormula}(h:HLocal Γ f)(hn:HLocal Γ (.neg f)):Nonempty (HLocal Γ botD):=by
  obtain ⟨e⟩:=hilbert_explosion f botD
  exact ⟨.mp (.mp (.closed e) hn) h⟩

theorem andIntroH (f g:DFormula):Nonempty (HilbertPA (.imp f (.imp g (dand f g)))):=by
  obtain ⟨d⟩:=hilbert_dni g
  obtain ⟨p⟩:=implication_false_formula f (.neg g)
  have q:HLocal [g,f] (dand f g):=.mp (.mp (.closed p) (.hyp (by simp))) (.mp (.closed d) (.hyp (by simp)))
  obtain ⟨r⟩:=discharge q
  obtain ⟨s⟩:=discharge r
  exact local_empty s

theorem andLeftH (f g:DFormula):Nonempty (HilbertPA (.imp (dand f g) f)):=by
  obtain ⟨e⟩:=hilbert_explosion f (.neg g)
  obtain ⟨c⟩:=contraposition_formula (.neg f) (.imp f (.neg g))
  obtain ⟨d⟩:=hilbert_dn f
  exact hilbert_comp (.mp c e) d
theorem andRightH (f g:DFormula):Nonempty (HilbertPA (.imp (dand f g) g)):=by
  obtain ⟨c⟩:=contraposition_formula (.neg g) (.imp f (.neg g))
  obtain ⟨d⟩:=hilbert_dn g
  exact hilbert_comp (.mp c (.k (.neg g) f)) d

theorem orLeftH (f g:DFormula):Nonempty (HilbertPA (.imp f (dor f g))):=by
  obtain ⟨e⟩:=hilbert_explosion f g
  have q:HLocal [.neg f,f] g:=.mp (.mp (.closed e) (.hyp (by simp))) (.hyp (by simp))
  obtain ⟨r⟩:=discharge q
  obtain ⟨s⟩:=discharge r
  exact local_empty s
theorem orRightH (f g:DFormula):Nonempty (HilbertPA (.imp g (dor f g))):=⟨.k g (.neg f)⟩

-- Explicit classical disjunction elimination, derived syntactically.
theorem orCasesH (f g r:DFormula):
    Nonempty (HilbertPA (.imp (dor f g) (.imp (.imp f r) (.imp (.imp g r) r)))):=by
  let a:=dor f g;let p:=DFormula.imp f r;let q:=DFormula.imp g r
  obtain ⟨c⟩:=contraposition_formula f r
  have hn:HLocal [.neg r,q,p,a] (.neg f):=
    .mp (.mp (.closed c) (.hyp (by simp [p]))) (.hyp (by simp))
  have hg:HLocal [.neg r,q,p,a] g:=.mp (.hyp (by simp [a,dor])) hn
  have hr:HLocal [.neg r,q,p,a] r:=.mp (.hyp (by simp [q])) hg
  obtain ⟨bot⟩:=hlFalse hr (.hyp (by simp))
  obtain ⟨z⟩:=hlByContra bot
  obtain ⟨s⟩:=discharge z
  obtain ⟨t⟩:=discharge s
  obtain ⟨w⟩:=discharge t
  exact local_empty w

theorem dHyp (Γ:DFormula):DProof Γ Γ:=⟨hilbert_ident Γ⟩
theorem dClosed (Γ:DFormula){f:DFormula}(h:Nonempty (HilbertPA f)):DProof Γ f:=by
  obtain ⟨p⟩:=h
  exact ⟨.mp (.k f Γ) p⟩
theorem dMP {Γ f g:DFormula}(h:DProof Γ (.imp f g))(hf:DProof Γ f):DProof Γ g:=by
  obtain ⟨p⟩:=h;obtain ⟨q⟩:=hf
  exact ⟨.mp (.mp (.s Γ f g) p) q⟩
theorem dWeaken {Γ Δ f:DFormula}(h:DProof Γ f)(w:DProof Δ Γ):DProof Δ f:=by
  obtain ⟨p⟩:=h;obtain ⟨q⟩:=w
  exact hilbert_comp q p
theorem dAnd {Γ f g:DFormula}(hf:DProof Γ f)(hg:DProof Γ g):DProof Γ (dand f g):=
  dMP (dMP (dClosed Γ (andIntroH f g)) hf) hg
theorem dLeft (f g:DFormula):DProof (dand f g) f:=andLeftH f g
theorem dRight (f g:DFormula):DProof (dand f g) g:=andRightH f g

theorem dImpIntro {Γ f g:DFormula}(h:DProof (dand Γ f) g):DProof Γ (.imp f g):=by
  obtain ⟨p⟩:=h
  obtain ⟨a⟩:=andIntroH Γ f
  have q:HLocal [f,Γ] g:=.mp (.closed p) (.mp (.mp (.closed a) (.hyp (by simp))) (.hyp (by simp)))
  obtain ⟨r⟩:=discharge q
  obtain ⟨s⟩:=discharge r
  exact local_empty s

theorem dOrLeft {Γ f g:DFormula}(hf:DProof Γ f):DProof Γ (dor f g):=dMP (dClosed Γ (orLeftH f g)) hf
theorem dOrRight {Γ f g:DFormula}(hg:DProof Γ g):DProof Γ (dor f g):=dMP (dClosed Γ (orRightH f g)) hg
theorem dOrCases {Γ f g r:DFormula}(h:DProof Γ (dor f g))(hf:DProof (dand Γ f) r)
    (hg:DProof (dand Γ g) r):DProof Γ r:=
  dMP (dMP (dMP (dClosed Γ (orCasesH f g r)) h) (dImpIntro hf)) (dImpIntro hg)

theorem dNotIntro {Γ f:DFormula}(h:DProof (dand Γ f) botD):DProof Γ (.neg f):=by
  have hp:=dImpIntro h
  have hn:=dMP (dClosed Γ (contraposition_formula f botD)) hp
  obtain ⟨d⟩:=hilbert_dni topD
  exact dMP hn (dClosed Γ ⟨.mp d (.refl _)⟩)

theorem dFalse {Γ f:DFormula}(h:DProof Γ f)(hn:DProof Γ (.neg f)):DProof Γ botD:=
  dMP (dMP (dClosed Γ (hilbert_explosion f botD)) hn) h

theorem dAllIntro {Γ f:DFormula}(h:DProof (liftFormula Γ) f):DProof Γ (.all f):=by
  obtain ⟨p⟩:=h
  exact ⟨.mp (.all_shift Γ f) (.all_intro p)⟩

theorem dAllElim {Γ f:DFormula}(h:DProof Γ (.all f))(t:PATerm):DProof Γ (instAny f t):=
  dMP (dClosed Γ ⟨.all_elim f t⟩) h

theorem dExIntro {Γ f:DFormula}(h:DProof Γ (instAny f t)):DProof Γ (.ex f):=
  dMP (dClosed Γ (hilbert_ex_intro f t)) h

-- Existential elimination with the actual capture-avoiding context lift.
theorem dExElim {Γ f g:DFormula}(h:DProof Γ (.ex f))
    (hs:DProof (dand (liftFormula Γ) f) (liftFormula g)):DProof Γ g:=by
  have hi:=dImpIntro hs
  have hc:DProof (liftFormula Γ) (.imp (.neg (liftFormula g)) (.neg f)):=
    dMP (dClosed _ (contraposition_formula f (liftFormula g))) hi
  have hall:DProof Γ (.all (.imp (liftFormula (.neg g)) (.neg f))) :=dAllIntro hc
  have hd:DProof Γ (.imp (.neg g) (.all (.neg f))):=
    dMP (dClosed Γ ⟨.all_shift (.neg g) (.neg f)⟩) hall
  have he:DProof Γ (.neg (.all (.neg f))):=dMP (dClosed Γ ⟨.ex_dual_rev f⟩) h
  have hh:=dMP (dClosed Γ (contraposition_formula (.neg g) (.all (.neg f)))) hd
  exact dMP (dClosed Γ (hilbert_dn g)) (dMP hh he)

theorem dTopElim {f:DFormula}(h:DProof topD f):Nonempty (HilbertPA f):=by
  obtain ⟨p⟩:=h
  exact ⟨.mp p (.refl _)⟩

#print axioms dAnd
#print axioms dOrCases
#print axioms dNotIntro
#print axioms dAllIntro
#print axioms dExElim
end ATG.PAResearch.L2757
