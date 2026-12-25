import PaperIVPowerJacobian1087
import PaperIVGeneralRoots1087

namespace ATG.PaperIVPowerChain1087
open ATG.PaperIVGeneralDegree1087 Polynomial

variable {K E:Type*} [Field K] [Fintype K] [Field E] [Algebra K E]

theorem degree_cast_ne_zero (d:Nat)
    (hsupport:∀ p,p.Prime→p∣d→p∣Fintype.card K-1):
    (d:K)≠0 :=by
  intro hzero
  obtain ⟨k,hp,hq⟩:=FiniteField.card K (ringChar K)
  have hk:(k:Nat)≠0:=Nat.ne_of_gt k.pos
  have hdiv:ringChar K∣Fintype.card K:=by rw [hq]; exact dvd_pow_self _ hk
  have hs:=hsupport (ringChar K) hp (ringChar.dvd hzero)
  have hh:=Nat.dvd_sub hdiv hs
  have he:Fintype.card K-(Fintype.card K-1)=1:=by
    have hq':0<Fintype.card K:=Fintype.card_pos
    omega
  rw [he] at hh
  exact hp.not_dvd_one hh

theorem general_power_chain_exact_transverse (n d:Nat)(hd:2≤d)
    (hsupport:∀ p,p.Prime→p∣d→p∣Fintype.card K-1)
    (h4:2∣d→4∣Fintype.card K-1)
    (a:K)(ha:orderOf a=Fintype.card K-1)(ha0:a≠0)
    (hsplit:((X^(d^(n+1))-C a:K[X]).map (algebraMap K E)).Splits):
    Nat.card (Point n d (algebraMap K E a))=d^(n+1) ∧
    ∀ y:Point n d (algebraMap K E a),
      (minpoly K (y.val 0)).natDegree=d^(n+1) ∧
      (∀ i,y.val i=(y.val 0)^(d^i.val)) ∧
      Matrix.det (jacobian n d (algebraMap K E a) y.val)≠0 :=by
  refine ⟨power_chain_point_card n d (by omega) hsupport h4 a ha ha0 hsplit,?_⟩
  intro y
  obtain ⟨hm,hcoords⟩:=power_chain_point_minpoly_degree n d (by omega) hsupport h4 a ha ha0 y
  have hcast:(d:E)≠0:=by
    have hh:=degree_cast_ne_zero (K:=K) d hsupport
    have he:algebraMap K E (d:K)≠0:=(_root_.map_ne_zero (algebraMap K E)).2 hh
    simpa only [map_natCast] using he
  exact ⟨hm,hcoords,jacobian_det_nonzero n d _ y.val ((_root_.map_ne_zero (algebraMap K E)).2 ha0) hcast y.property⟩

#print axioms degree_cast_ne_zero
#print axioms general_power_chain_exact_transverse
end ATG.PaperIVPowerChain1087
