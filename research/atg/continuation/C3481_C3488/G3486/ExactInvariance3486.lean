import MagnitudeD3486
import MagnitudeSyntax3486

namespace G3486
open G3446 ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.PaperII.BinarySharpSAT1071 ATG.BinaryPVGrammarBits
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {P:Structure}{H:SmallFacts P}

def MagnitudeD : Form 0:=magClosed OrdinaryTDecFormula

theorem small_paid_order (O:PaidOrder (Big P)):PaidOrder (SmallModel P H):=by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro a;exact O.order.refl a.val
  · intro a b c hab hbc;exact O.order.trans a.val b.val c.val hab hbc
  · intro a;exact O.order.zero a.val
  · intro a b;exact O.order.addL a.val b.val
  · intro a b;exact O.order.addR a.val b.val
  · intro a b c d h1 h2;exact O.order.addMono a.val b.val c.val d.val h1 h2
  · intro a b c d h1 h2;exact O.order.mulMono a.val b.val c.val d.val h1 h2
  · intro a;exact Subtype.ext (O.one_mul a.val)
  · intro a;exact Subtype.ext (O.mul_one a.val)

-- All-magnitude rewriting needs no comprehension or sharp induction at
-- all once the elementary length image and arithmetic laws are available.
include H in
theorem magnitude_D_equiv (O:PaidOrder (Big P))(hm:∃F:P.Carrier,MarkedI (Big P) F):
    ATG.BinaryPVFOL.Holds P Fin.elim0 MagnitudeD ↔
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec := by
  unfold MagnitudeD magClosed BinaryTDec
  exact (magCompile_exact P _ _ _ _).trans ((full_formula_sem (Big P) O _ _).trans
    ((full_tdec_equiv (H:=H) O hm).trans
      ((full_formula_sem (SmallModel P H) (small_paid_order O) _ _).symm.trans
        (literal_closed_exact P H _).symm)))

theorem marked_one_of_elementary (P:Structure)
    (ha:plus P (smallZero P) (smallOne P)=smallOne P)
    (hL:L P (smallOne P)=smallOne P)
    (hb:P.func bitCode ![smallOne P,smallZero P]=smallOne P):
    MarkedI (Big P) (smallOne P):=by
  exact ⟨smallZero P,hL.trans ha.symm,hb⟩

-- Specialization to canonical S₂¹ length models and arbitrary ordinary
-- magnitude-carrier witnesses in the same finite formula.
theorem magnitude_D_equiv_v0 (O:PaidOrder (Big P))(HV:FullFormula.Satisfies (SmallModel P H) V0.Axiom):
    ATG.BinaryPVFOL.Holds P Fin.elim0 MagnitudeD ↔
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec := by
  obtain ⟨F,hF⟩:=marked_exists_v0 (SmallModel P H) HV (smallZero P)
  exact magnitude_D_equiv (H:=H) O ⟨F,(big_marked_iff (H:=H) O F).mpr hF⟩

#print axioms small_paid_order
#print axioms magnitude_D_equiv
#print axioms marked_one_of_elementary
#print axioms magnitude_D_equiv_v0
end
end G3486
