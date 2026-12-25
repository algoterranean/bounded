import PaperIPMMCommonSwitching

/-! Exact natural-number quantitative switching bound; no probability
division, ceilings, or asymptotic assertions are hidden in this result. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {N k J l s r : Nat}

theorem choose_desc_ratio (N l s : Nat) (hs:s≤l) (hl:l≤N) :
    (N-s).choose (l-s)*N.descFactorial s=N.choose l*l.descFactorial s := by
  have hns:s≤N:=hs.trans hl
  apply Nat.mul_left_cancel (Nat.factorial_pos (N-s))
  -- Instead cancel the factorials corresponding to free deleted rows.
  have hA:=Nat.factorial_mul_descFactorial hns
  have hB:=Nat.factorial_mul_descFactorial hs
  have hC:=Nat.choose_mul_factorial_mul_factorial (show l-s≤N-s by omega)
  have hD:=Nat.choose_mul_factorial_mul_factorial hl
  have hsub : N-s-(l-s)=N-l:=by omega
  rw [hsub] at hC
  -- Both sides of the desired identity are proportional to N! by
  -- the same positive factor; direct multiplication proves equality.
  apply Nat.mul_left_cancel (Nat.factorial_pos (l-s))
  apply Nat.mul_left_cancel (Nat.factorial_pos (N-l))
  calc
    _ = ((N-s).choose (l-s)*(l-s).factorial*(N-l).factorial)*((N-s).factorial*N.descFactorial s) := by ring
    _ = (N-s).factorial*N.factorial := by rw [hC,hA]
    _ = (N-s).factorial*(N.choose l*l.factorial*(N-l).factorial) := by rw [hD]
    _ = (N-s).factorial*(N.choose l*((l-s).factorial*l.descFactorial s)*(N-l).factorial) := by rw [hB]
    _ = _ := by ring

theorem choose_ratio_bound (N l s : Nat) (hs:s≤l) (hl:l≤N) :
    (N-s).choose (l-s)*(N+1-s)^s≤N.choose l*l^s := by
  calc
    _ ≤ (N-s).choose (l-s)*N.descFactorial s :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N s)
    _ = N.choose l*l.descFactorial s := choose_desc_ratio N l s hs hl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow l s)

def scaleNumerator (k J l r s : Nat) := 2*l^(r*s)*(J*r)^s*(s*k+1)^(r*s)*l^s

theorem bad_scale_bound (F : Family N k J) (hl:0<l) (hroom:2*(r*s)*(r*s)≤l)
    (hs:s≤l) (hN:l≤N) :
    Fintype.card (BadR (Bad F s r : Restriction N k l→Prop))*(N+1-s)^s ≤
      Fintype.card (Restriction N k l)*scaleNumerator k J l r s := by
  have hp : 0<N.choose l := Nat.pos_of_ne_zero (Nat.choose_ne_zero hN)
  apply Nat.le_of_mul_le_mul_left _ hp
  have h:=simultaneous_bad_bound (l:=l) (s:=s) (r:=r) F hl hroom
  have hh:=Nat.mul_le_mul_right ((N+1-s)^s) h
  have hq:=choose_ratio_bound N l s hs hN
  calc
    _ = (Fintype.card (BadR (Bad F s r : Restriction N k l→Prop))*N.choose l)*(N+1-s)^s := by ring
    _ ≤ (Fintype.card (Restriction N k l)*(2*l^(r*s))*decoderBound N k l J r s)*(N+1-s)^s := hh
    _ = (Fintype.card (Restriction N k l)*(2*l^(r*s))*(J*r)^s*(s*k+1)^(r*s))*((N-s).choose (l-s)*(N+1-s)^s) := by unfold decoderBound;ring
    _ ≤ (Fintype.card (Restriction N k l)*(2*l^(r*s))*(J*r)^s*(s*k+1)^(r*s))*(N.choose l*l^s) :=
      Nat.mul_le_mul_left _ hq
    _ = _ := by unfold scaleNumerator;ring

theorem restriction_positive (N k l : Nat) (h:l≤N) : 0<Fintype.card (Restriction N k l) := by
  have hc:=incidence_count (N:=N) (k:=k) (l:=l)
  by_contra hn
  have hz : Fintype.card (Restriction N k l)=0:=by omega
  rw [hz,Nat.zero_mul] at hc
  have hpos : 0<N.factorial^k*N.choose l := Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _)) (Nat.pos_of_ne_zero (Nat.choose_ne_zero h))
  omega

theorem exists_good_restriction (F : Family N k J) (hl:0<l) (hroom:2*(r*s)*(r*s)≤l)
    (hs:s≤l) (hN:l≤N) (hscale:scaleNumerator k J l r s<(N+1-s)^s) :
    ∃ R : Restriction N k l,¬Bad F s r R := by
  by_contra hn
  push_neg at hn
  let e : Restriction N k l ≃ BadR (Bad F s r : Restriction N k l→Prop) :=
    ⟨fun R=>⟨R,hn R⟩,Subtype.val,fun _=>rfl,fun _=>rfl⟩
  have hcard:=Fintype.card_congr e
  have h:=bad_scale_bound (l:=l) F hl hroom hs hN
  rw [←hcard] at h
  have hlt:=Nat.mul_lt_mul_of_pos_left hscale (restriction_positive N k l hN)
  omega

#print axioms choose_desc_ratio
#print axioms choose_ratio_bound
#print axioms bad_scale_bound
#print axioms restriction_positive
#print axioms exists_good_restriction
end
end PaperI.PMM
