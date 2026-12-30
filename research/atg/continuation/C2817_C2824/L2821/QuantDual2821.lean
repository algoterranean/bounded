import GenericInstances2821
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2709
set_option maxHeartbeats 1000000

-- Genuine Hilbert proof transformation of classical quantifier duality,
-- without external semantic completeness.
def allMono2821 {f g:DFormula}(p:HilbertPA (.imp f g)):
    HilbertPA (.imp (.all f) (.all g)):=
  .mp (.all_distrib f g) (.all_intro p)

theorem exNegToNegAll2821 (f:DFormula):
    Nonempty (HilbertPA (.imp (.ex (.neg f)) (.neg (.all f)))):=by
  obtain ⟨d⟩:=hilbert_dni f
  obtain ⟨c⟩:=hilbert_contra (allMono2821 d)
  exact hilbert_comp (.ex_dual_rev (.neg f)) c

theorem allToNegExNeg2821 (f:DFormula):
    Nonempty (HilbertPA (.imp (.all f) (.neg (.ex (.neg f))))):=by
  obtain ⟨p⟩:=exNegToNegAll2821 f
  obtain ⟨c⟩:=hilbert_contra p
  obtain ⟨d⟩:=hilbert_dni (.all f)
  exact hilbert_comp d c

theorem twoExNegToTwoNegAll2821 (f:DFormula):
    Nonempty (HilbertPA (.imp (.ex (.ex (.neg f))) (.neg (.all (.all f))))):=by
  obtain ⟨p⟩:=allToNegExNeg2821 f
  obtain ⟨c⟩:=hilbert_contra (allMono2821 p)
  exact hilbert_comp (.ex_dual_rev (.ex (.neg f))) c

theorem twoInstanceNegUniversal2821 {f:DFormula}(e d:Nat)
    (h:Nonempty (HilbertPA (twoInstance2821 (.neg f) e d))):
    Nonempty (HilbertPA (.neg (.all (.all (substF (instanceMatrixMap2821 e d) f))))):=by
  obtain ⟨p⟩:=h
  obtain ⟨q⟩:=twoExNegToTwoNegAll2821 (substF (instanceMatrixMap2821 e d) f)
  exact ⟨.mp q p⟩

#print axioms exNegToNegAll2821
#print axioms allToNegExNeg2821
#print axioms twoExNegToTwoNegAll2821
#print axioms twoInstanceNegUniversal2821
end ATG.PAResearch.L2781
