import Std
namespace A2758
variable {W : Type}
def Complete (T:W→Prop)(P:W→W→Prop):Prop := ∀ f,T f→∃ p,P f p
def BoundLengths (len:W→Nat)(C:Nat):Prop := ∀ w,len w≤C
def EFB (len:W→Nat)(T:W→Prop)(P:W→W→Prop)(r C:Nat):Prop :=
  ∀ f,T f→∃ p,P f p ∧ len p≤C*(len f+2)^r

theorem complete_bound_coeff (len:W→Nat)(T:W→Prop)(P:W→W→Prop)
    (r C:Nat)(h:Complete T P)(hb:BoundLengths len C):EFB len T P r C := by
  intro f hf
  obtain ⟨p,hp⟩:=h f hf
  refine ⟨p,hp,Nat.le_trans (hb p) ?_⟩
  have hpos:1≤(len f+2)^r:=Nat.pow_pos (by omega)
  exact Nat.le_trans (by simp) (Nat.mul_le_mul_left C hpos)

theorem coeff_complete (len:W→Nat)(T:W→Prop)(P:W→W→Prop)
    (r C:Nat)(h:EFB len T P r C):Complete T P := by
  intro f hf
  obtain ⟨p,hp,_⟩:=h f hf
  exact ⟨p,hp⟩

/-- The fixed zero exponent is deliberately a diagnostic for a numerical
coefficient that has no corresponding physical word length carrier. -/
theorem zero_coeff_length (len:W→Nat)(T:W→Prop)(P:W→W→Prop)(C:Nat)
    (dom:∀ f p,P f p→len f≤len p)
    (pad:∀ w,∃ f,T f∧len w≤len f)
    (h:EFB len T P 0 C):BoundLengths len C:=by
  intro w
  obtain ⟨f,hf,hfw⟩:=pad w
  obtain ⟨p,hp,hcap⟩:=h f hf
  exact Nat.le_trans hfw (Nat.le_trans (dom f p hp) (by simpa using hcap))

theorem zero_coeff_iff (len:W→Nat)(T:W→Prop)(P:W→W→Prop)(C:Nat)
    (dom:∀ f p,P f p→len f≤len p)
    (pad:∀ w,∃ f,T f∧len w≤len f):
    EFB len T P 0 C ↔ Complete T P ∧ BoundLengths len C :=
  ⟨fun h=>⟨coeff_complete _ _ _ _ _ h,zero_coeff_length _ _ _ _ dom pad h⟩,
    fun h=>complete_bound_coeff _ _ _ _ _ h.1 h.2⟩

theorem no_carrier_above (len:W→Nat)(C:Nat)(h:BoundLengths len C):
    ¬∃ w,len w>C := by
  rintro ⟨w,hw⟩
  exact Nat.not_lt_of_ge (h w) hw

/-- A physically paid coefficient entails the fixed-power cofinal
upper bound, unlike the naked coefficient of a length-bounded model. -/
theorem carrier_gives_eventual (len:W→Nat)(T:W→Prop)(P:W→W→Prop)
    (r C:Nat)(h:EFB len T P r C):
    ∀ f,T f→C≤len f+2→∃ p,P f p∧len p≤(len f+2)^(r+1) := by
  intro f hf hc
  obtain ⟨p,hp,hcap⟩:=h f hf
  refine ⟨p,hp,Nat.le_trans hcap ?_⟩
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (by simpa only [Nat.mul_comm] using Nat.le_refl ((len f+2) * (len f+2)^r))
  
/-- Finite arithmetic at a paid binary logarithmic scale.  The model
argument instantiates each external standard k separately. -/
theorem power_smash (j k:Nat)(h:k≤j):
    (2^j)^k≤2^((j+1)*(j+1)) := by
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    j*k≤j*j:=Nat.mul_le_mul_left _ h
    _≤(j+1)*(j+1):=Nat.mul_le_mul (by omega) (by omega)

theorem finite_scale_cap (len:W→Nat)(j:Nat)
    (h:∀ w,∃ k,k≤j∧len w≤(2^j)^k):
    BoundLengths len (2^((j+1)*(j+1))) := by
  intro w
  obtain ⟨k,hk,hw⟩:=h w
  exact Nat.le_trans hw (power_smash _ _ hk)

#print axioms complete_bound_coeff
#print axioms coeff_complete
#print axioms zero_coeff_length
#print axioms zero_coeff_iff
#print axioms no_carrier_above
#print axioms carrier_gives_eventual
#print axioms power_smash
#print axioms finite_scale_cap
end A2758
