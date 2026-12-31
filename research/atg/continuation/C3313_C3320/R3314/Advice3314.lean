import Std
namespace R3314
def pair (a b : Nat) : Nat := (a+b)*(a+b)+a
theorem pair_range (a b : Nat) :
    (a+b)*(a+b) ≤ pair a b ∧ pair a b < (a+b+1)*(a+b+1) := by
  unfold pair
  constructor
  · omega
  · have h : (a+b+1)*(a+b+1) =
        (a+b)*(a+b)+(a+b)+(a+b)+1 := by
      simp [Nat.add_mul,Nat.mul_add]
      omega
    rw [h]
    omega
theorem pair_injective (a b c d : Nat) (h : pair a b = pair c d) :
    a=c ∧ b=d := by
  have hab := pair_range a b
  have hcd := pair_range c d
  have hs : a+b=c+d := by
    rcases Nat.lt_trichotomy (a+b) (c+d) with hlt|heq|hgt
    · have hh := Nat.mul_le_mul (show a+b+1≤c+d by omega)
        (show a+b+1≤c+d by omega)
      omega
    · exact heq
    · have hh := Nat.mul_le_mul (show c+d+1≤a+b by omega)
        (show c+d+1≤a+b by omega)
      omega
  unfold pair at h
  rw [hs] at h
  omega

/-- Advice bit means every bounded output is genuinely negative. -/
theorem advice_complement {I F W : Type}
    (Q : I → F) (Val : F → W → Prop)
    (V : I → Prop)
    (exact_ : ∀ x, (∃ w, Val (Q x) w) ↔ V x) :
    (∀ x w, ¬Val (Q x) w) ↔ ¬∃ x,V x := by
  constructor
  · intro h ⟨x,hx⟩
    obtain ⟨w,hw⟩ := (exact_ x).mpr hx
    exact h x w hw
  · intro h x w hw
    exact h ⟨x,(exact_ x).mp ⟨w,hw⟩⟩

theorem checked_advice_sound {I F W : Type}
    (Q : I → F) (Val : F → W → Prop)
    (bit : Prop) (safe : bit → ∀ x w, ¬ Val (Q x) w)
    (h : bit) : ∀ x w, ¬Val (Q x) w := safe h

/-- Local proof certificate soundness calibrated exactly against Con:
    explicit bad output converts proof of bit to contradiction syntactically. -/
theorem reflection_equiv {M I F W : Type}
    (accept : M → Prop) (output : M → I → F) (Val : F → W → Prop)
    (contr : Prop)
    (bad_to_contr : ∀ m x w, accept m → Val (output m x) w → contr)
    (contr_to_bad : contr → ∃ m x w, accept m ∧ Val (output m x) w) :
    (∀ m x w, accept m → ¬Val (output m x) w) ↔ ¬contr := by
  constructor
  · intro h hc
    obtain ⟨m,x,w,ha,hv⟩ := contr_to_bad hc
    exact h m x w ha hv
  · intro h m x w ha hv
    exact h (bad_to_contr m x w ha hv)

#print axioms pair_range
#print axioms pair_injective
#print axioms advice_complement
#print axioms checked_advice_sound
#print axioms reflection_equiv
end R3314
