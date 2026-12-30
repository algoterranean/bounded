import ObjectAppend
namespace D2602
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVBaseAxioms
open D2554.Formed D2554.Literal D2586
noncomputable section
set_option maxHeartbeats 3000000

theorem quota_std (s x:Nat):quotaM standardStructure s x=(outerBase s)^x.size:=by
  unfold quotaM
  rw [standard_value,quota_exact,stateFrame_exact,←size_bits]
  rfl
theorem prior_std (s x j p:Nat)(h:j≤x.size):
  priorM standardStructure s x j p=D2554.prior (outerBase s) p j:=by
  unfold priorM
  rw [standard_value,priorIndex_exact]
  · rw [stateFrame_exact];rfl
  · exact h
theorem digit_std (s x j p:Nat)(h:j≤x.size):
  digitM standardStructure s x j p=G2420.digit (outerBase s) p j:=by
  unfold digitM
  rw [standard_value,digitIndex_exact]
  · rw [stateFrame_exact];rfl
  · exact h
theorem append_std (s x p r:Nat):
  appendM standardStructure s x p r=G2420.append (outerBase s) p x.size r:=by
  unfold appendM
  rw [standard_value,appendCell_exact,stateFrame_exact,←size_bits]
  rfl

theorem half_size (x:Nat)(hx:x≠0):x.size=(x/2).size+1:=by
  have h:=size_half x hx
  change x.size=(x/2).size+1 at h
  exact h

theorem half_size_le (x:Nat):(x/2).size≤x.size:=by
  by_cases hx:x=0
  · simp [hx]
  · rw [half_size x hx];omega

theorem standard_radix_laws:RadixLaws standardStructure:=by
  constructor
  · intro s x
    change Nat at s x
    change (0:Nat)≤(quotaM standardStructure s x : Nat)
    omega
  · intro s
    change Nat at s
    change (1:Nat)≤(quotaM standardStructure s (0:Nat): Nat)
    rw [quota_std,Nat.size_zero,pow_zero]
  · intro j
    change Nat at j
    change ¬j+1≤Nat.size 0
    simp
  · intro x t h
    change Nat at x t
    change x.size≤t.size at h
    change (x/2).size≤t.size
    exact (half_size_le x).trans h
  · intro x j hx hj
    change Nat at x j
    change x≠0 at hx
    change j+1≤x.size at hj
    change j+1≤(x/2).size ∨ j=(x/2).size
    rw [half_size x hx] at hj
    omega
  · intro s x p r hx hp hr
    change Nat at s x p r
    change x≠0 at hx
    change p+1≤quotaM standardStructure s (x/2) at hp
    change r+1≤quotaM standardStructure s (1:Nat) at hr
    change Nat.le (Nat.succ (appendM standardStructure s (x/2) p r)) (quotaM standardStructure s x)
    rw [quota_std] at hp hr ⊢
    rw [append_std,half_size x hx]
    rw [Nat.size_one,pow_one] at hr
    have hh:=G2420.append_bound (outerBase s) p (x/2).size r (by omega) (by omega)
    exact Nat.succ_le_of_lt hh
  · intro s x t p r hx hp hr hg
    change Nat at s x t p r
    change x≠0 at hx
    change p+1≤quotaM standardStructure s (x/2) at hp
    change r+1≤quotaM standardStructure s (1:Nat) at hr
    change x.size≤t.size at hg
    change Nat.le (appendM standardStructure s (x/2) p r) (quotaM standardStructure s t)
    rw [quota_std] at hp hr ⊢
    rw [append_std]
    rw [Nat.size_one,pow_one] at hr
    have hh:=G2420.append_bound (outerBase s) p (x/2).size r (by omega) (by omega)
    rw [←half_size x hx] at hh
    exact hh.le.trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) hg)
  · intro s x j p r hx hj
    change Nat at s x j p r
    change x≠0 at hx
    change j+1≤(x/2).size at hj
    change priorM standardStructure s x j (appendM standardStructure s (x/2) p r)=
      priorM standardStructure s (x/2) j p ∧
      digitM standardStructure s x j (appendM standardStructure s (x/2) p r)=
      digitM standardStructure s (x/2) j p
    have h1:j≤x.size:=by rw [half_size x hx];omega
    have h2:j≤(x/2).size:=by omega
    rw [append_std,prior_std _ _ _ _ h1,prior_std _ _ _ _ h2,
      digit_std _ _ _ _ h1,digit_std _ _ _ _ h2]
    exact ⟨D2554.append_prior _ _ _ _ _ h2,
      G2420.append_digit_old _ _ _ _ _ (Nat.two_pow_pos _) (by omega)⟩
  · intro s x p r hx hp hr
    change Nat at s x p r
    change x≠0 at hx
    change p+1≤quotaM standardStructure s (x/2) at hp
    change r+1≤quotaM standardStructure s (1:Nat) at hr
    change priorM standardStructure s x (x/2).size (appendM standardStructure s (x/2) p r)=p ∧
      digitM standardStructure s x (x/2).size (appendM standardStructure s (x/2) p r)=r
    rw [quota_std] at hp hr
    rw [Nat.size_one,pow_one] at hr
    have hx2:(x/2).size≤x.size:=half_size_le x
    rw [append_std,prior_std _ _ _ _ hx2,digit_std _ _ _ _ hx2]
    refine ⟨?_,G2420.append_digit_last _ _ _ _ (Nat.two_pow_pos _) (by omega) (by omega)⟩
    rw [D2554.append_prior _ _ _ _ _ (by omega)]
    unfold D2554.prior
    exact Nat.mod_eq_of_lt (by omega)

#print axioms quota_std
#print axioms append_std
#print axioms standard_radix_laws
end
end D2602
