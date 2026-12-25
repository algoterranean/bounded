import PaperIITraceChronology
/-! Explicit fixed ordinary polynomial physical horizon for exact complete
row streams. The source clock remains exactly b^d, including d=0. -/
set_option maxHeartbeats 500000
namespace ATG.PaperII.TraceBound
open PCMFiveSector (offset)
open PaperI.Native

def outerDegree (q d:Nat):Nat:=2*d+q+26

theorem budget_arithmetic (q n L R z:Nat)
    (hR:1≤R) (hLR:L≤R) (hLL:L*L≤R) (hnL:n*L≤R) (hnR:n≤R)
    (hz:z≤R) :
    z+L*(q+2*n+65*L+190+40*L+153)+(q+2*n+65*L+190)+1≤(2*q+1000)*R := by
  have hqL:q*L≤q*R:=Nat.mul_le_mul_left q hLR
  have hqR:q≤q*R:=by simpa using Nat.mul_le_mul_left q hR
  have he:L*(q+2*n+65*L+190+40*L+153)=q*L+2*(n*L)+105*(L*L)+343*L:=by ring
  rw [he,show (2*q+1000)*R=2*(q*R)+1000*R by ring]
  omega

theorem abstract_bound (q d n b L R T z K:Nat)
    (hb:2≤b) (nb:n≤b) (hL:L=b^d) (hR:R=b^(2*d+13))
    (hT:T=b^(outerDegree q d)) (hK:K=q+2*n+65*L+190)
    (hcap:offset 0 L 5≤R) (hz:z≤R) :
    offset 0 L 5≤T ∧ L<T ∧ z+L*(K+40*L+153)+K+1≤T := by
  have hRp:0<R:=by rw [hR]; exact Nat.pow_pos (by omega)
  have hLR:L≤R:=by rw [hL,hR]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hbR:b≤R:=by
    rw [hR]
    have hh: b^1≤b^(2*d+13):=Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hh
  have hLL:L*L≤R:=by
    rw [hL,hR,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hnL:n*L≤R:=by
    apply (Nat.mul_le_mul_right L nb).trans
    rw [hL,hR,←Nat.pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hsum:=budget_arithmetic q n L R z hRp hLR hLL hnL (nb.trans hbR) hz
  have hfactor:2*q+1000≤b^(q+13):=by
    have hq:q≤2^q:=ProducerBasic.le_pow q
    have hpos:1≤2^q:=Nat.one_le_pow _ _ (by decide)
    have he:2^q*(2^13)≤b^(q+13):=by rw [←Nat.pow_add];exact Nat.pow_le_pow_left hb _
    norm_num at he
    omega
  have hbig:(2*q+1000)*R≤T:=by
    rw [hR,hT,outerDegree,show 2*d+q+26=(q+13)+(2*d+13) by omega,show b^((q+13)+(2*d+13))=b^(q+13)*b^(2*d+13) from Nat.pow_add _ _ _]
    exact Nat.mul_le_mul_right _ hfactor
  have hRT:R≤T:=by
    have hm:R≤(2*q+1000)*R:=by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right R (show 1≤2*q+1000 by omega)
    exact Nat.le_trans hm hbig
  have hLT:L<R:=by unfold offset at hcap; omega
  rw [hK]
  exact ⟨hcap.trans hRT,hLT.trans_le hRT,hsum.trans hbig⟩

theorem bound (q d n:Nat):
    let b:=n+2
    let L:=b^d
    let K:=q+2*n+65*L+190
    let T:=b^(outerDegree q d)
    offset 0 L 5≤T ∧ L<T ∧
      PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(K+40*L+153)+K+1≤T := by
  intro b L K T
  have hb:2≤b:=by dsimp [b];omega
  let R:=b^(2*d+13)
  let z:=PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)
  obtain ⟨hcap,hinit⟩:=PCMFullClockWrapper.wrapper_bound b d hb
  have hc:offset 0 L 5≤R:=hcap
  have hi:z+L*(40*L+152)+1≤R:=hinit
  have hz:z≤R:=(Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hi)
  exact abstract_bound q d n b L R T z K hb (by dsimp [b];omega) rfl rfl rfl rfl hc hz

#print axioms budget_arithmetic
#print axioms abstract_bound
#print axioms bound
end ATG.PaperII.TraceBound
